#[cfg(feature = "parallel")]
use rayon::prelude::*;

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

use codec::{Decode, DecodeWithMemTracking, Encode, MaxEncodedLen};
use scale_info::TypeInfo;

use ark_ec::{AffineRepr, CurveConfig, short_weierstrass::Affine};
use ark_ff::Field;
use ark_std::{collections::BTreeSet, format, string::ToString, vec, vec::Vec};
use bulletproofs::r1cs::{VerificationTuple, batch_verify_with_rng};
use bulletproofs::{BulletproofGens, PedersenGens};
use curve_tree_relations::curve_tree::Root;

use rand_core::{CryptoRng, RngCore};

use bounded_collections::{BoundedVec, Get};

use super::WrappedCanonical;
use crate::curve_tree::*;
use crate::*;
use dock_crypto_utils::randomized_mult_checker::{
    PairRandomizedMultCheckerGuard, RandomizedMultChecker, RandomizedMultCheckerGuard,
};
use polymesh_dart_bp::leg as bp_leg;
use polymesh_dart_bp::util::{batch_verify_bp_with_rng, invert_secret_key};
use polymesh_dart_common::{
    AssetId, Balance, LegId, MAX_ASSET_ID, MAX_LEG_ENCRYPTION_SIZE, MAX_MEDIATOR_ENCRYPTION_SIZE,
    MediatorId,
};
use zeroize::Zeroizing;

pub mod proofs;
pub use proofs::*;

pub mod instant;
pub use instant::*;

/// Counts of the legs and sender/receiver affirmations in a settlement (batched or instant).
#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, TypeInfo, PartialEq, Eq)]
pub struct SettlementCounts {
    pub leg_count: u32,
    pub sender_count: u64,
    pub receiver_count: u64,
    pub mediator_count: u64,
}

impl SettlementCounts {
    pub fn total_affirmations(&self) -> u64 {
        self.sender_count + self.receiver_count + self.mediator_count
    }
}

/// The settlement reference is the hash of the settlement creation proof.
#[derive(
    Copy,
    Clone,
    Debug,
    Default,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    PartialEq,
    Eq,
    Hash,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "utoipa", schema(value_type = String, examples("0x0000000000000000000000000000000000000000000000000000000000000000"), format = Binary))]
pub struct SettlementRef(#[cfg_attr(feature = "serde", serde(with = "human_hex"))] pub [u8; 32]);

impl ark_std::fmt::Display for SettlementRef {
    fn fmt(&self, f: &mut ark_std::fmt::Formatter<'_>) -> ark_std::fmt::Result {
        write!(f, "0x{}", hex::encode(&self.0[..]))
    }
}

/// FromStr for SettlementRef from hex string.
impl core::str::FromStr for SettlementRef {
    type Err = hex::FromHexError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let mut buf = [0u8; 32];
        hex::decode_to_slice(strip_hex_prefix(s), &mut buf[..])?;
        Ok(SettlementRef(buf))
    }
}

#[derive(
    Copy,
    Clone,
    Debug,
    Default,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    PartialEq,
    Eq,
    Hash,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
pub struct LegRef {
    /// The settlement reference.
    pub settlement: SettlementRef,
    /// The leg ID within the settlement.
    #[cfg_attr(feature = "utoipa", schema(examples(0), value_type = u8))]
    pub leg_id: LegId,
}

impl ark_std::fmt::Display for LegRef {
    fn fmt(&self, f: &mut ark_std::fmt::Formatter<'_>) -> ark_std::fmt::Result {
        write!(f, "{}-{}", self.settlement, self.leg_id)
    }
}

impl LegRef {
    pub fn new(settlement: SettlementRef, leg_id: LegId) -> Self {
        Self { settlement, leg_id }
    }

    /// Returns the leg ID.
    pub fn leg_id(&self) -> LegId {
        self.leg_id
    }

    /// Returns the settlement reference.
    pub fn settlement_ref(&self) -> SettlementRef {
        self.settlement
    }

    /// The settlement/leg context to tie proofs to a leg.
    pub fn context(&self) -> Vec<u8> {
        (&self.settlement, self.leg_id).encode()
    }
}

/// Context of the proof of leg `idx`. Binds the memo, the root block and every leg encryption of the
/// settlement.
fn leg_proof_initial_ctx(
    memo: &[u8],
    root_block: BlockNumber,
    legs_digest: &[u8; 32],
    idx: LegId,
) -> Vec<u8> {
    (memo, root_block, legs_digest, idx).encode()
}

/// Digest of all the leg encryptions of a settlement.
fn leg_encryptions_digest<'a>(leg_encs: impl IntoIterator<Item = &'a LegEncrypted>) -> [u8; 32] {
    let leg_encs: Vec<&LegEncrypted> = leg_encs.into_iter().collect();
    blake2_256(&leg_encs)
}

#[derive(
    Copy,
    Clone,
    Debug,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    PartialEq,
    Eq,
    Hash,
)]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub enum LegRoleKind {
    Sender,
    Receiver,
    Auditor,
    Mediator,
}

impl LegRoleKind {
    pub fn is_sender_or_receiver(&self) -> bool {
        matches!(self, Self::Sender | Self::Receiver)
    }

    pub fn is_sender(&self) -> bool {
        matches!(self, Self::Sender)
    }
}

#[derive(
    Copy,
    Clone,
    Debug,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    PartialEq,
    Eq,
    Hash,
)]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct LegRole {
    pub kind: LegRoleKind,
    pub index: Option<u8>,
}

impl LegRole {
    pub fn sender() -> Self {
        Self {
            kind: LegRoleKind::Sender,
            index: None,
        }
    }

    pub fn receiver() -> Self {
        Self {
            kind: LegRoleKind::Receiver,
            index: None,
        }
    }

    pub fn auditor(index: u8) -> Self {
        Self {
            kind: LegRoleKind::Auditor,
            index: Some(index),
        }
    }

    pub fn mediator(index: u8) -> Self {
        Self {
            kind: LegRoleKind::Mediator,
            index: Some(index),
        }
    }

    pub fn is_sender_or_receiver(&self) -> bool {
        self.kind.is_sender_or_receiver()
    }

    pub fn is_sender(&self) -> bool {
        self.kind.is_sender()
    }
}

/// The decrypted leg details in the Dart BP protocol.
#[derive(
    Copy,
    Clone,
    Debug,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    PartialEq,
    Eq,
    Hash,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
pub struct Leg {
    /// The sender's encryption public key.
    #[cfg_attr(feature = "utoipa", schema(value_type = String, format = Binary, examples("0xceae8587b3e968b9669df8eb715f73bcf3f7a9cd3c61c515a4d80f2ca59c8114")))]
    pub sender: EncryptionPublicKey,
    /// The receiver's encryption public key.
    #[cfg_attr(feature = "utoipa", schema(value_type = String, format = Binary, examples("0xceae8587b3e968b9669df8eb715f73bcf3f7a9cd3c61c515a4d80f2ca59c8114")))]
    pub receiver: EncryptionPublicKey,
    /// Asset id.
    #[cfg_attr(feature = "utoipa", schema(examples(1), value_type = u64))]
    pub asset_id: AssetId,
    /// The amount for the asset in the leg.
    #[cfg_attr(feature = "utoipa", schema(examples(1000), value_type = u64))]
    pub amount: Balance,
}

/// A leg decrypted with the keys of one of its roles. `sender` or `receiver` is `None` when the leg
/// hides that party's key from the decrypting sender or receiver.
#[derive(
    Copy,
    Clone,
    Debug,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    PartialEq,
    Eq,
    Hash,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
pub struct DecryptedLeg {
    /// The sender's encryption public key.
    #[cfg_attr(feature = "utoipa", schema(value_type = Option<String>, format = Binary, examples("0xceae8587b3e968b9669df8eb715f73bcf3f7a9cd3c61c515a4d80f2ca59c8114")))]
    pub sender: Option<EncryptionPublicKey>,
    /// The receiver's encryption public key.
    #[cfg_attr(feature = "utoipa", schema(value_type = Option<String>, format = Binary, examples("0xceae8587b3e968b9669df8eb715f73bcf3f7a9cd3c61c515a4d80f2ca59c8114")))]
    pub receiver: Option<EncryptionPublicKey>,
    /// Asset id.
    #[cfg_attr(feature = "utoipa", schema(examples(1), value_type = u64))]
    pub asset_id: AssetId,
    /// The amount for the asset in the leg.
    #[cfg_attr(feature = "utoipa", schema(examples(1000), value_type = u64))]
    pub amount: Balance,
}

impl From<Leg> for DecryptedLeg {
    fn from(leg: Leg) -> Self {
        Self {
            sender: Some(leg.sender),
            receiver: Some(leg.receiver),
            asset_id: leg.asset_id,
            amount: leg.amount,
        }
    }
}

impl TryFrom<DecryptedLeg> for Leg {
    type Error = Error;

    /// Errors with `LegDecryptionError` when the sender or receiver key is `None`.
    fn try_from(leg: DecryptedLeg) -> Result<Self, Error> {
        Ok(Self {
            sender: leg.sender.ok_or_else(|| {
                Error::LegDecryptionError("Receiver cannot see sender".to_string())
            })?,
            receiver: leg.receiver.ok_or_else(|| {
                Error::LegDecryptionError("Sender cannot see receiver".to_string())
            })?,
            asset_id: leg.asset_id,
            amount: leg.amount,
        })
    }
}

impl Leg {
    pub fn new(
        sender: EncryptionPublicKey,
        receiver: EncryptionPublicKey,
        asset_id: AssetId,
        amount: Balance,
    ) -> Result<Self, Error> {
        Ok(Self {
            sender,
            receiver,
            asset_id,
            amount,
        })
    }

    pub fn encrypt<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
        config: bp_leg::LegEncConfig,
        asset_enc_keys: Vec<PallasA>,
        asset_med_keys: Vec<PallasA>,
        public_enc_keys: Vec<PallasA>,
    ) -> Result<(bp_leg::Leg<PallasA>, LegEncrypted, LegEncryptionRandomness), Error> {
        let (leg, leg_enc, leg_enc_rand) = self.encrypt_without_encoding::<_, ()>(
            rng,
            config,
            asset_enc_keys,
            asset_med_keys,
            public_enc_keys,
        )?;
        Ok((
            leg,
            LegEncrypted::new(leg_enc)?,
            LegEncryptionRandomness::new(leg_enc_rand)?,
        ))
    }

    pub fn encrypt_without_encoding<R: RngCore + CryptoRng, T: DartLimits>(
        &self,
        rng: &mut R,
        config: bp_leg::LegEncConfig,
        asset_enc_keys: Vec<PallasA>,
        asset_med_keys: Vec<PallasA>,
        public_enc_keys: Vec<PallasA>,
    ) -> Result<
        (
            bp_leg::Leg<PallasA>,
            bp_leg::LegEncryption<PallasA>,
            bp_leg::LegEncryptionRandomness<PallasScalar>,
        ),
        Error,
    > {
        if asset_enc_keys.len() > T::MaxAssetEncryptionKeys::get() as usize
            || asset_med_keys.len() > T::MaxAssetMediators::get() as usize
            || public_enc_keys.len() > T::MaxPublicEncKeys::get() as usize
        {
            return Err(Error::TooManyKeys);
        }
        let leg = bp_leg::Leg::new(
            self.sender.get_affine()?,
            self.receiver.get_affine()?,
            self.amount,
            self.asset_id,
            asset_enc_keys,
            asset_med_keys,
            public_enc_keys,
        )?;
        let (leg_enc, leg_enc_rand) = leg.encrypt(
            rng,
            config,
            dart_gens().enc_key_gen(),
            dart_gens().leg_asset_value_gen(),
        )?;
        Ok((leg, leg_enc, leg_enc_rand))
    }

    pub fn sender(&self) -> Result<EncryptionPublicKey, Error> {
        Ok(self.sender)
    }

    pub fn receiver(&self) -> Result<EncryptionPublicKey, Error> {
        Ok(self.receiver)
    }

    pub fn asset_id(&self) -> AssetId {
        self.asset_id
    }

    pub fn amount(&self) -> Balance {
        self.amount
    }
}

/// Which of the sender and receiver can decrypt the other's public key.
#[derive(Clone, Copy, Debug, Encode, Decode, TypeInfo, PartialEq, Eq, DecodeWithMemTracking)]
pub enum PartyVisibility {
    /// Neither party can decrypt the other's public key.
    NoVisibility,
    /// Both parties can decrypt the other's public key.
    FullVisibility,
    /// Only the sender can decrypt the receiver's public key.
    OnlySenderSeesReceiver,
    /// Only the receiver can decrypt the sender's public key.
    OnlyReceiverSeesSender,
}

impl From<PartyVisibility> for bp_leg::PartyVisibility {
    fn from(v: PartyVisibility) -> Self {
        match v {
            PartyVisibility::NoVisibility => bp_leg::PartyVisibility::NoVisibility,
            PartyVisibility::FullVisibility => bp_leg::PartyVisibility::FullVisibility,
            PartyVisibility::OnlySenderSeesReceiver => {
                bp_leg::PartyVisibility::OnlySenderSeesReceiver
            }
            PartyVisibility::OnlyReceiverSeesSender => {
                bp_leg::PartyVisibility::OnlyReceiverSeesSender
            }
        }
    }
}

/// Configuration for a leg's encryption and proof generation.
///
/// This mirrors [`polymesh_dart_bp::leg::LegEncConfig`] but derives SCALE codec traits
/// so it can be serialized as part of `LegBuilder`.
#[derive(Clone, Copy, Debug, Encode, Decode, TypeInfo, PartialEq, Eq, DecodeWithMemTracking)]
pub struct LegConfig {
    /// Which of the sender and receiver can decrypt the other's public key.
    pub visibility: PartyVisibility,
    /// If `true`, asset-id is revealed in the leg else a curve-tree membership proof in the asset
    /// tree is created
    pub reveal_asset_id: bool,
}

impl Default for LegConfig {
    /// By default, both parties see each other and the asset-id is hidden.
    fn default() -> Self {
        Self {
            visibility: PartyVisibility::FullVisibility,
            reveal_asset_id: false,
        }
    }
}

impl From<LegConfig> for bp_leg::LegEncConfig {
    fn from(c: LegConfig) -> Self {
        Self {
            visibility: c.visibility.into(),
            reveal_asset_id: c.reveal_asset_id,
        }
    }
}

/// A helper type to build the encrypted leg and its proof in the Dart BP protocol.
///
/// This builder type is different from the `Leg` type, which represents the decrypted leg details.
/// The `Leg` type doesn't hold the sender/receiver encryption keys that are needed to encrypt the leg
/// and generate the proof.
///
/// The leg builder holds the necessary information to create a leg, encrypt it, and generate the proof.
/// It is used as part of the settlement building process.
#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking)]
pub struct LegBuilder {
    pub sender: AccountPublicKeys,
    pub receiver: AccountPublicKeys,
    pub asset: AssetState,
    pub amount: Balance,
    /// Encryption and proof configuration for this leg.
    pub config: LegConfig,
    /// Public encryption keys specified by the leg creator (not tied to the asset).
    pub public_enc_keys: Vec<EncryptionPublicKey>,
}

impl LegBuilder {
    /// Creates a new leg with the given sender, receiver, asset ID, amount, and public keys.
    pub fn new(
        sender: AccountPublicKeys,
        receiver: AccountPublicKeys,
        asset: AssetState,
        amount: Balance,
        public_enc_keys: Vec<EncryptionPublicKey>,
    ) -> Self {
        Self {
            sender,
            receiver,
            asset,
            amount,
            config: LegConfig::default(),
            public_enc_keys,
        }
    }

    /// Encrypts the leg.
    pub fn encrypt<R: RngCore + CryptoRng, T: DartLimits>(
        &self,
        rng: &mut R,
    ) -> Result<EncryptedLeg<'_>, Error> {
        let leg = Leg::new(
            self.sender.enc,
            self.receiver.enc,
            self.asset.asset_id,
            self.amount,
        )?;
        let (enc_keys, med_keys) = self.asset.get_encryption_and_mediator_keys()?;
        let public_enc_keys: Vec<PallasA> = self
            .public_enc_keys
            .iter()
            .map(|pk| pk.get_affine())
            .collect::<Result<_, _>>()?;
        let (leg, leg_enc, leg_enc_rand) = leg.encrypt_without_encoding::<_, T>(
            rng,
            self.config.into(),
            enc_keys,
            med_keys,
            public_enc_keys,
        )?;
        Ok(EncryptedLeg {
            builder: self,
            leg,
            leg_enc,
            leg_enc_rand,
        })
    }
}

pub struct EncryptedLeg<'a> {
    builder: &'a LegBuilder,
    leg: bp_leg::Leg<PallasA>,
    leg_enc: bp_leg::LegEncryption<PallasA>,
    leg_enc_rand: bp_leg::LegEncryptionRandomness<PallasScalar>,
}

impl EncryptedLeg<'_> {
    pub fn leg_enc(&self) -> Result<LegEncrypted, Error> {
        LegEncrypted::new(self.leg_enc.clone())
    }

    pub fn prove<
        R: RngCore + CryptoRng,
        T: DartLimits,
        C: CurveTreeConfig<
                F0 = <VestaParameters as CurveConfig>::ScalarField,
                F1 = <PallasParameters as CurveConfig>::ScalarField,
                P0 = VestaParameters,
                P1 = PallasParameters,
            >,
    >(
        self,
        rng: &mut R,
        ctx: &[u8],
        asset_tree: &impl CurveTreeLookup<ASSET_TREE_L, ASSET_TREE_M, C>,
    ) -> Result<AnySettlementLegProof<T, C>, Error> {
        let Self {
            builder,
            leg,
            leg_enc,
            leg_enc_rand,
        } = self;
        let asset_id = builder.asset.asset_id;
        if builder.config.reveal_asset_id {
            let leg_proof = SettlementLegProofRevealedAssetId::new(
                rng,
                leg,
                asset_id,
                leg_enc,
                leg_enc_rand,
                builder.public_enc_keys.clone(),
                ctx,
            )?;
            Ok(AnySettlementLegProof::RevealedAssetId(leg_proof))
        } else {
            let asset_data = builder.asset.asset_data()?;
            let leg_proof = SettlementLegProof::new(
                rng,
                leg,
                leg_enc,
                leg_enc_rand,
                asset_data,
                builder.public_enc_keys.clone(),
                ctx,
                asset_tree,
            )?;
            Ok(AnySettlementLegProof::HiddenAssetId(leg_proof))
        }
    }
}

/// A settlement leg proof that can be either hidden-asset-id or revealed-asset-id.
///
/// When the asset-id is hidden, the proof includes a curve tree membership proof.
/// When the asset-id is revealed, a simpler proof (`PublicAssetLegCreationProof`) is used instead.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T, C))]
pub enum AnySettlementLegProof<T: DartLimits = (), C: CurveTreeConfig = AssetTreeConfig> {
    /// Asset ID is hidden; uses `SettlementLegProof` with curve-tree membership.
    HiddenAssetId(SettlementLegProof<T, C>),
    /// Asset ID is publicly revealed; uses `SettlementLegProofRevealedAssetId`.
    RevealedAssetId(SettlementLegProofRevealedAssetId<T>),
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <VestaParameters as CurveConfig>::ScalarField,
            F1 = <PallasParameters as CurveConfig>::ScalarField,
            P0 = VestaParameters,
            P1 = PallasParameters,
        >,
> AnySettlementLegProof<T, C>
{
    pub fn leg_enc(&self) -> &LegEncrypted {
        match self {
            Self::HiddenAssetId(p) => &p.leg_enc,
            Self::RevealedAssetId(p) => &p.leg_enc,
        }
    }

    pub fn revealed_asset_id(&self) -> Option<AssetId> {
        match self {
            Self::HiddenAssetId(_) => None,
            Self::RevealedAssetId(p) => Some(p.asset_id),
        }
    }

    pub fn mediator_count(&self, asset_lookup: &AssetKeysLookup) -> Result<usize, Error> {
        match self {
            Self::HiddenAssetId(p) => p.mediator_count(),
            Self::RevealedAssetId(p) => p.mediator_count(asset_lookup),
        }
    }

    pub fn get_mediator_ids(
        &self,
        asset_lookup: &AssetKeysLookup,
    ) -> Result<Vec<MediatorId>, Error> {
        match self {
            Self::HiddenAssetId(p) => p.get_mediator_ids(),
            Self::RevealedAssetId(p) => p.get_mediator_ids(asset_lookup),
        }
    }

    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        root: &Root<ASSET_TREE_L, ASSET_TREE_M, C::P0, C::P1>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        match self {
            Self::HiddenAssetId(p) => p.verify(ctx, root, rng),
            Self::RevealedAssetId(p) => p.verify(ctx, asset_lookup, rng),
        }
    }

    pub(crate) fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        root: &Root<ASSET_TREE_L, ASSET_TREE_M, C::P0, C::P1>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
        rmc: Option<&mut RandomizedMultChecker<PallasA>>,
    ) -> Result<
        (
            VerificationTuple<Affine<C::P0>>,
            VerificationTuple<Affine<C::P1>>,
        ),
        Error,
    > {
        match self {
            Self::HiddenAssetId(p) => p.batched_verify(ctx, root, rng, rmc),
            Self::RevealedAssetId(p) => {
                let odd_tuple = p.batched_verify(ctx, asset_lookup, rng, rmc)?;
                // Create an empty verification tuple for Vesta (even) since revealed asset ID
                // proofs only operate on Pallas curve.
                let even_tuple = VerificationTuple {
                    proof_dependent_points: vec![],
                    proof_dependent_scalars: vec![],
                    fixed_point_scalars: vec![],
                };
                Ok((even_tuple, odd_tuple))
            }
        }
    }
}

#[derive(Clone, Encode, Decode, DecodeWithMemTracking)]
pub struct SettlementBuilder<T: DartLimits = ()> {
    pub memo: Vec<u8>,
    pub legs: Vec<LegBuilder>,
    paths: Option<MultiLeafPathAndRoot<ASSET_TREE_L, ASSET_TREE_M, AssetTreeConfig>>,
    _marker: core::marker::PhantomData<T>,
}

impl<T: DartLimits> SettlementBuilder<T> {
    pub fn new(memo: &[u8]) -> Self {
        Self::new_full(memo, 0, None)
    }

    pub fn new_full(
        memo: &[u8],
        block_number: BlockNumber,
        root: Option<CompressedCurveTreeRoot<ASSET_TREE_L, ASSET_TREE_M, AssetTreeConfig>>,
    ) -> Self {
        let paths = if let Some(root) = root {
            Some(MultiLeafPathAndRoot::new_root(block_number, root))
        } else {
            None
        };
        Self {
            memo: memo.to_vec(),
            legs: Vec::new(),
            paths,
            _marker: core::marker::PhantomData,
        }
    }

    pub fn new_root(
        memo: &[u8],
        block_number: BlockNumber,
        root: CompressedCurveTreeRoot<ASSET_TREE_L, ASSET_TREE_M, AssetTreeConfig>,
    ) -> Self {
        Self::new_full(memo, block_number, Some(root))
    }

    pub fn block(&self) -> BlockNumber {
        self.paths.as_ref().map(|p| p.block_number()).unwrap_or(0)
    }

    pub fn add_path(
        &mut self,
        asset_id: AssetId,
        path: CurveTreePath<ASSET_TREE_L, AssetTreeConfig>,
    ) -> Result<(), Error> {
        if let Some(paths) = &mut self.paths {
            paths.push_path(asset_id as LeafIndex, path)
        } else {
            Err(Error::CurveTreeRootNotFound)
        }
    }

    pub fn leg(mut self, leg: LegBuilder) -> Self {
        self.add_leg(leg);
        self
    }

    pub fn add_leg(&mut self, leg: LegBuilder) {
        self.legs.push(leg);
    }

    pub fn build<R: RngCore + CryptoRng>(
        self,
        rng: &mut R,
    ) -> Result<SettlementProof<T, AssetTreeConfig>, Error> {
        self.build_with_context(&[], rng)
    }

    pub fn build_with_context<R: RngCore + CryptoRng>(
        self,
        ctx: &[u8],
        rng: &mut R,
    ) -> Result<SettlementProof<T, AssetTreeConfig>, Error> {
        if let Some(paths) = &self.paths {
            self.encrypt_and_prove_with_context(ctx, rng, paths)
        } else {
            Err(Error::CurveTreeRootNotFound)
        }
    }

    pub fn encrypt_and_prove<
        R: RngCore + CryptoRng,
        C: CurveTreeConfig<
                F0 = <VestaParameters as CurveConfig>::ScalarField,
                F1 = <PallasParameters as CurveConfig>::ScalarField,
                P0 = VestaParameters,
                P1 = PallasParameters,
            >,
    >(
        &self,
        rng: &mut R,
        asset_tree: impl CurveTreeLookup<ASSET_TREE_L, ASSET_TREE_M, C>,
    ) -> Result<SettlementProof<T, C>, Error> {
        self.encrypt_and_prove_with_context(&[], rng, asset_tree)
    }

    pub fn encrypt_and_prove_with_context<
        R: RngCore + CryptoRng,
        C: CurveTreeConfig<
                F0 = <VestaParameters as CurveConfig>::ScalarField,
                F1 = <PallasParameters as CurveConfig>::ScalarField,
                P0 = VestaParameters,
                P1 = PallasParameters,
            >,
    >(
        &self,
        ctx: &[u8],
        rng: &mut R,
        asset_tree: impl CurveTreeLookup<ASSET_TREE_L, ASSET_TREE_M, C>,
    ) -> Result<SettlementProof<T, C>, Error> {
        let memo = BoundedVec::try_from(self.memo.clone())
            .map_err(|_| Error::BoundedContainerSizeLimitExceeded)?;
        // TODO: need to collect all asset leaf paths based on the `root_block` number.
        // To avoid getting paths based on different roots if a new block is produced during proof generation.
        let root_block = try_block_number(asset_tree.get_block_number()?)?;

        if self.legs.len() > LegId::MAX as usize {
            return Err(Error::UnsupportedNumberOfLegs(self.legs.len()));
        }

        let encrypted_legs = self
            .legs
            .iter()
            .map(|leg_builder| leg_builder.encrypt::<_, T>(rng))
            .collect::<Result<Vec<_>, _>>()?;
        let leg_encs = encrypted_legs
            .iter()
            .map(|leg| leg.leg_enc())
            .collect::<Result<Vec<_>, _>>()?;
        let legs_digest = leg_encryptions_digest(&leg_encs);

        let mut legs = Vec::with_capacity(encrypted_legs.len());

        for (idx, encrypted_leg) in encrypted_legs.into_iter().enumerate() {
            let operation_ctx =
                leg_proof_initial_ctx(&memo, root_block, &legs_digest, idx as LegId);
            let composed_ctx = compose_ctx(ctx, &operation_ctx);
            let leg_proof = encrypted_leg.prove(rng, &composed_ctx, &asset_tree)?;
            legs.push(leg_proof);
        }

        let legs =
            BoundedVec::try_from(legs).map_err(|_| Error::BoundedContainerSizeLimitExceeded)?;
        Ok(SettlementProof {
            memo,
            root_block,
            legs,
        })
    }
}

#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T, C))]
pub struct SettlementProof<T: DartLimits = (), C: CurveTreeConfig = AssetTreeConfig> {
    pub memo: BoundedVec<u8, T::MaxSettlementMemoLength>,
    pub root_block: BlockNumber,

    pub legs: BoundedVec<AnySettlementLegProof<T, C>, T::MaxSettlementLegs>,
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <VestaParameters as CurveConfig>::ScalarField,
            F1 = <PallasParameters as CurveConfig>::ScalarField,
            P0 = VestaParameters,
            P1 = PallasParameters,
        >,
> SettlementProof<T, C>
{
    pub fn settlement_ref(&self) -> SettlementRef {
        SettlementRef(blake2_256(self))
    }

    fn legs_digest(&self) -> [u8; 32] {
        leg_encryptions_digest(self.legs.iter().map(|leg| leg.leg_enc()))
    }

    #[cfg(test)]
    pub(crate) fn leg_ctx(&self, idx: usize) -> Vec<u8> {
        leg_proof_initial_ctx(
            &self.memo,
            self.root_block,
            &self.legs_digest(),
            idx as LegId,
        )
    }

    /// Get leg and sender, receiver and mediator affirmation counts.
    pub fn count_leg_affirmations(
        &self,
        asset_lookup: &AssetKeysLookup,
    ) -> Result<SettlementCounts, Error> {
        let mut leg_count: u64 = 0;
        let mut mediator_count = 0;

        for leg_aff in &self.legs {
            leg_count += 1;
            mediator_count += leg_aff.mediator_count(asset_lookup)? as u64;
        }

        Ok(SettlementCounts {
            leg_count: leg_count as u32,
            sender_count: leg_count,
            receiver_count: leg_count,
            mediator_count,
        })
    }

    /// Get the set of revealed asset IDs in the settlement proof.
    pub fn revealed_asset_ids(&self) -> BTreeSet<AssetId> {
        let mut asset_ids = BTreeSet::new();
        for leg_proof in &self.legs {
            if let Some(asset_id) = leg_proof.revealed_asset_id() {
                asset_ids.insert(asset_id);
            }
        }
        asset_ids
    }

    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        asset_tree: impl ValidateCurveTreeRoot<ASSET_TREE_L, ASSET_TREE_M, C>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        self.verify_with_context(&[], asset_tree, asset_lookup, rng)
    }

    pub fn verify_with_context<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        asset_tree: impl ValidateCurveTreeRoot<ASSET_TREE_L, ASSET_TREE_M, C>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        // Get the curve tree root.
        let root = asset_tree
            .get_block_root(self.root_block.into())
            .ok_or_else(|| {
                log::error!("Invalid root for settlement proof");
                Error::CurveTreeRootNotFound
            })?;
        let root = root.root_node()?;
        if self.legs.len() > LegId::MAX as usize {
            return Err(Error::UnsupportedNumberOfLegs(self.legs.len()));
        }
        let legs_digest = self.legs_digest();
        let proof_rngs = reseed_rngs(rng, self.legs.len());

        #[cfg(feature = "parallel")]
        let legs = self.legs.par_iter().zip(proof_rngs);
        #[cfg(not(feature = "parallel"))]
        let legs = self.legs.iter().zip(proof_rngs);

        // NOTE: If we don't care which leg failed, then leg.verify could accept an RMC
        legs.enumerate().try_for_each(|(idx, (leg, mut leg_rng))| {
            let operation_ctx =
                leg_proof_initial_ctx(&self.memo, self.root_block, &legs_digest, idx as LegId);
            let composed_ctx = compose_ctx(ctx, &operation_ctx);
            leg.verify(&composed_ctx, &root, asset_lookup, &mut leg_rng)
        })
    }

    pub fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        asset_tree: impl ValidateCurveTreeRoot<ASSET_TREE_L, ASSET_TREE_M, C>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        self.batched_verify_with_context(&[], asset_tree, asset_lookup, rng)
    }

    pub fn batched_verify_with_context<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        asset_tree: impl ValidateCurveTreeRoot<ASSET_TREE_L, ASSET_TREE_M, C>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        let batch_size = self.legs.len();
        if batch_size < 2 {
            return self.verify_with_context(ctx, asset_tree, asset_lookup, rng);
        }

        // Get the curve tree root.
        let root = asset_tree
            .get_block_root(self.root_block.into())
            .ok_or_else(|| {
                log::error!("Invalid root for settlement proof");
                Error::CurveTreeRootNotFound
            })?;
        let root = root.root_node()?;
        if self.legs.len() > LegId::MAX as usize {
            return Err(Error::UnsupportedNumberOfLegs(self.legs.len()));
        }
        let legs_digest = self.legs_digest();
        let leg_ctx = |idx: usize| {
            let operation_ctx =
                leg_proof_initial_ctx(&self.memo, self.root_block, &legs_digest, idx as LegId);
            compose_ctx(ctx, &operation_ctx)
        };

        #[cfg(feature = "parallel")]
        let tuples = self
            .legs
            .par_iter()
            .zip(reseed_rngs(rng, batch_size))
            .enumerate()
            .map(|(idx, (leg, mut leg_rng))| {
                let guard = RandomizedMultCheckerGuard::new_using_rng(&mut leg_rng);
                guard.with_err(Error::RMCVerifyError, |rmc| {
                    leg.batched_verify(&leg_ctx(idx), &root, asset_lookup, &mut leg_rng, Some(rmc))
                })
            })
            .collect::<Result<Vec<_>, Error>>()?;

        #[cfg(not(feature = "parallel"))]
        let tuples = {
            let guard = RandomizedMultCheckerGuard::new_using_rng(rng);
            guard.with_err(Error::RMCVerifyError, |rmc| {
                self.legs
                    .iter()
                    .enumerate()
                    .map(|(idx, leg)| {
                        leg.batched_verify(&leg_ctx(idx), &root, asset_lookup, rng, Some(rmc))
                    })
                    .collect::<Result<Vec<_>, Error>>()
            })?
        };

        let mut even_tuples = Vec::with_capacity(batch_size);
        let mut odd_tuples = Vec::with_capacity(batch_size);
        for (even, odd) in tuples {
            // If any tuple is empty which can happen when asset id is revealed
            if !even.fixed_point_scalars.is_empty() {
                even_tuples.push(even);
            }
            if !odd.fixed_point_scalars.is_empty() {
                odd_tuples.push(odd);
            }
        }

        Self::batch_verify_tuples(even_tuples, odd_tuples, rng)?;

        Ok(())
    }

    fn batch_verify_tuples<R: RngCore + CryptoRng>(
        even_tuples: Vec<VerificationTuple<Affine<C::P0>>>,
        odd_tuples: Vec<VerificationTuple<Affine<C::P1>>>,
        rng: &mut R,
    ) -> Result<(), Error> {
        // This could be moved to helper but i want helpers to do minimum error handling
        let params = C::parameters();
        if !even_tuples.is_empty() && !odd_tuples.is_empty() {
            batch_verify_bp_with_rng(
                even_tuples,
                odd_tuples,
                params.even_parameters.pc_gens(),
                params.odd_parameters.pc_gens(),
                params.even_parameters.bp_gens(),
                params.odd_parameters.bp_gens(),
                rng,
            )?;
        } else if !even_tuples.is_empty() {
            batch_verify_with_rng(
                even_tuples,
                params.even_parameters.pc_gens(),
                params.even_parameters.bp_gens(),
                rng,
            )?
        } else {
            batch_verify_with_rng(
                odd_tuples,
                params.odd_parameters.pc_gens(),
                params.odd_parameters.bp_gens(),
                rng,
            )?
        }
        Ok(())
    }
}

type BPSettlementTxnProof<C> = bp_leg::leg_proof::LegCreationProof<
    ASSET_TREE_L,
    <C as CurveTreeConfig>::F1,
    <C as CurveTreeConfig>::F0,
    <C as CurveTreeConfig>::P1,
    <C as CurveTreeConfig>::P0,
>;

/// The proof for a settlement leg in the Dart BP protocol.
///
/// This is to prove that the leg includes the correct encryption of the leg details and
/// that the correct auditor/mediator for the asset is included in the leg.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T, C))]
pub struct SettlementLegProof<T: DartLimits, C: CurveTreeConfig = AssetTreeConfig> {
    pub leg_enc: LegEncrypted,
    /// Public encryption keys specified by the leg creator (not tied to the asset).
    pub public_enc_keys: BoundedVec<EncryptionPublicKey, T::MaxPublicEncKeys>,

    pub(crate) inner: BoundedCanonical<BPSettlementTxnProof<C>, T::MaxInnerProofSize>,
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <VestaParameters as CurveConfig>::ScalarField,
            F1 = <PallasParameters as CurveConfig>::ScalarField,
            P0 = VestaParameters,
            P1 = PallasParameters,
        >,
> SettlementLegProof<T, C>
{
    pub(crate) fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        leg: bp_leg::Leg<PallasA>,
        leg_enc: bp_leg::LegEncryption<PallasA>,
        leg_enc_rand: bp_leg::LegEncryptionRandomness<PallasScalar>,
        asset_data: AssetCommitmentData,
        public_enc_keys: Vec<EncryptionPublicKey>,
        ctx: &[u8],
        asset_tree: &impl CurveTreeLookup<ASSET_TREE_L, ASSET_TREE_M, C>,
    ) -> Result<Self, Error> {
        let asset_path = asset_tree.get_path_to_leaf_index(leg.core.asset_id as LeafIndex)?;
        let asset_comm_params = get_asset_commitment_parameters();
        let root = asset_tree.root()?.root_node()?;

        let proof = bp_leg::leg_proof::LegCreationProof::new::<_, _, _>(
            rng,
            leg,
            leg_enc.clone(),
            leg_enc_rand,
            asset_path,
            asset_data,
            &root,
            ctx,
            asset_tree.params(),
            asset_comm_params,
            dart_gens().enc_key_gen(),
            dart_gens().leg_asset_value_gen(),
        )?;

        Ok(Self {
            leg_enc: LegEncrypted::new(leg_enc)?,
            public_enc_keys: public_enc_keys.try_into().map_err(|_| Error::TooManyKeys)?,

            inner: BoundedCanonical::wrap(&proof)?,
        })
    }

    pub fn mediator_count(&self) -> Result<usize, Error> {
        self.leg_enc.mediator_count()
    }

    pub fn get_mediator_ids(&self) -> Result<Vec<MediatorId>, Error> {
        self.leg_enc.get_mediator_ids()
    }

    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        root: &Root<ASSET_TREE_L, ASSET_TREE_M, C::P0, C::P1>,
        rng: &mut R,
    ) -> Result<(), Error> {
        let proof = self.inner.decode()?;
        self.verify_core(&proof, ctx, root, rng)
    }

    pub(crate) fn verify_core<R: RngCore + CryptoRng>(
        &self,
        proof: &BPSettlementTxnProof<C>,
        ctx: &[u8],
        root: &Root<ASSET_TREE_L, ASSET_TREE_M, C::P0, C::P1>,
        rng: &mut R,
    ) -> Result<(), Error> {
        let asset_comm_params = get_asset_commitment_parameters();
        let leg_enc = self.leg_enc.decode()?;
        log::debug!("Verify leg: {:?}", leg_enc);

        PairRandomizedMultCheckerGuard::new_using_rng(rng).with(
            |even_rmc, odd_rmc| -> Result<(), Error> {
                let public_enc_keys: Vec<PallasA> = self
                    .public_enc_keys
                    .iter()
                    .map(|pk| pk.get_affine())
                    .collect::<Result<_, _>>()?;
                proof.verify(
                    rng,
                    leg_enc,
                    &root,
                    public_enc_keys,
                    ctx,
                    C::parameters(),
                    asset_comm_params,
                    dart_gens().enc_key_gen(),
                    dart_gens().leg_asset_value_gen(),
                    Some((even_rmc, odd_rmc)),
                )?;
                Ok(())
            },
        )?;

        Ok(())
    }

    /// Verify this leg proof inside a batch of proofs.
    pub(crate) fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        root: &Root<ASSET_TREE_L, ASSET_TREE_M, C::P0, C::P1>,
        rng: &mut R,
        rmc: Option<&mut RandomizedMultChecker<PallasA>>,
    ) -> Result<
        (
            VerificationTuple<Affine<C::P0>>,
            VerificationTuple<Affine<C::P1>>,
        ),
        Error,
    > {
        let asset_comm_params = get_asset_commitment_parameters();
        let leg_enc = self.leg_enc.decode()?;
        log::debug!("Verify leg: {:?}", leg_enc);
        let proof = self.inner.decode()?;

        let public_enc_keys: Vec<PallasA> = self
            .public_enc_keys
            .iter()
            .map(|pk| pk.get_affine())
            .collect::<Result<_, _>>()?;

        let tuples = proof.verify_and_return_tuples(
            leg_enc,
            &root,
            public_enc_keys,
            ctx,
            C::parameters(),
            asset_comm_params,
            dart_gens().enc_key_gen(),
            dart_gens().leg_asset_value_gen(),
            rng,
            rmc,
        )?;
        Ok(tuples)
    }
}

/// Settlement leg proof with revealed asset ID using PublicAssetLegCreationProof.
///
/// Returns the leaf-level PedersenGens for the Pallas curve, used by
/// [`SettlementLegProofRevealedAssetId`] which operates on [`PallasParameters`].
fn get_leaf_level_pc_gens<'a>() -> &'a PedersenGens<PallasA> {
    get_pallas_layer_parameters().pc_gens()
}

/// Returns the leaf-level BulletproofGens for the Pallas curve, used by
/// [`SettlementLegProofRevealedAssetId`] which operates on [`PallasParameters`].
fn get_leaf_level_bp_gens<'a>() -> &'a BulletproofGens<PallasA> {
    get_pallas_layer_parameters().bp_gens()
}

/// This is used when the asset ID is revealed to the verifier, so there is no curve tree proof.
/// The auditor and mediator public keys are also known to the verifier.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct SettlementLegProofRevealedAssetId<T: DartLimits> {
    pub asset_id: AssetId,
    pub leg_enc: LegEncrypted,
    /// Public encryption keys specified by the leg creator (not tied to the asset).
    pub public_enc_keys: BoundedVec<EncryptionPublicKey, T::MaxPublicEncKeys>,

    pub(crate) inner: BoundedCanonical<
        bp_leg::public_asset_leg_proof::PublicAssetLegCreationProof<PallasParameters>,
        T::MaxInnerProofSize,
    >,
}

impl<T: DartLimits> SettlementLegProofRevealedAssetId<T> {
    pub(crate) fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        leg: bp_leg::Leg<PallasA>,
        asset_id: AssetId,
        leg_enc: bp_leg::LegEncryption<PallasA>,
        leg_enc_rand: bp_leg::LegEncryptionRandomness<PallasScalar>,
        public_enc_keys: Vec<EncryptionPublicKey>,
        ctx: &[u8],
    ) -> Result<Self, Error> {
        let leaf_level_pc_gens = get_leaf_level_pc_gens();
        let leaf_level_bp_gens = get_leaf_level_bp_gens();

        let proof = bp_leg::public_asset_leg_proof::PublicAssetLegCreationProof::new(
            rng,
            leg,
            leg_enc.clone(),
            leg_enc_rand,
            ctx,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            dart_gens().enc_key_gen(),
            dart_gens().leg_asset_value_gen(),
        )?;

        Ok(Self {
            asset_id,
            leg_enc: LegEncrypted::new(leg_enc)?,
            public_enc_keys: public_enc_keys.try_into().map_err(|_| Error::TooManyKeys)?,
            inner: BoundedCanonical::wrap(&proof)?,
        })
    }

    /// Legs with a revealed asset-id carry no mediator entries so the asset's registered mediators
    /// are used.
    pub fn mediator_count(&self, asset_lookup: &AssetKeysLookup) -> Result<usize, Error> {
        let (_, med_keys) = asset_lookup.get_keys(self.asset_id)?;
        Ok(med_keys.len())
    }

    pub fn get_mediator_ids(
        &self,
        asset_lookup: &AssetKeysLookup,
    ) -> Result<Vec<MediatorId>, Error> {
        Ok((0..self.mediator_count(asset_lookup)?)
            .map(|idx| idx as MediatorId)
            .collect())
    }

    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        let leg_enc = self.leg_enc.decode()?;
        if leg_enc.asset_id() != Some(self.asset_id) {
            return Err(Error::CryptoError("Asset ID mismatch".to_string()));
        }

        let (enc_keys, _) = asset_lookup.get_keys(self.asset_id)?;
        let leaf_level_pc_gens = get_leaf_level_pc_gens();
        let leaf_level_bp_gens = get_leaf_level_bp_gens();
        log::debug!("Verify leg with revealed asset id: {:?}", leg_enc);
        let proof = self.inner.decode()?;

        RandomizedMultCheckerGuard::new_using_rng(rng).with(|rmc| -> Result<(), Error> {
            let public_enc_keys: Vec<PallasA> = self
                .public_enc_keys
                .iter()
                .map(|pk| pk.get_affine())
                .collect::<Result<_, _>>()?;

            proof.verify(
                rng,
                leg_enc,
                self.asset_id,
                enc_keys,
                public_enc_keys,
                ctx,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
                dart_gens().enc_key_gen(),
                dart_gens().leg_asset_value_gen(),
                Some(rmc),
            )?;
            Ok(())
        })?;

        Ok(())
    }

    pub(crate) fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
        rmc: Option<&mut RandomizedMultChecker<PallasA>>,
    ) -> Result<VerificationTuple<PallasA>, Error> {
        let (enc_keys, _) = asset_lookup.get_keys(self.asset_id)?;
        let leaf_level_pc_gens = get_leaf_level_pc_gens();
        let leaf_level_bp_gens = get_leaf_level_bp_gens();
        let leg_enc = self.leg_enc.decode()?;
        let proof = self.inner.decode()?;

        let public_enc_keys: Vec<PallasA> = self
            .public_enc_keys
            .iter()
            .map(|pk| pk.get_affine())
            .collect::<Result<_, _>>()?;

        let tuple = proof.verify_and_return_tuples(
            leg_enc,
            self.asset_id,
            enc_keys,
            public_enc_keys,
            ctx,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            dart_gens().enc_key_gen(),
            dart_gens().leg_asset_value_gen(),
            rng,
            rmc,
        )?;

        Ok(tuple)
    }
}

pub type WrappedLegEncryptionRandomness =
    WrappedCanonical<bp_leg::LegEncryptionRandomness<PallasScalar>>;

#[derive(Clone, Encode, Decode, DecodeWithMemTracking)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "utoipa", schema(value_type = String, examples("0x0000000000000000000000000000000000000000000000000000000000000000"), format = Binary))]
pub struct LegEncryptionRandomness(WrappedLegEncryptionRandomness);

impl LegEncryptionRandomness {
    pub fn new(rand: bp_leg::LegEncryptionRandomness<PallasScalar>) -> Result<Self, Error> {
        Ok(Self(WrappedCanonical::wrap(&rand)?))
    }

    pub fn decode(&self) -> Result<bp_leg::LegEncryptionRandomness<PallasScalar>, Error> {
        self.0.decode()
    }
}

pub type WrappedLegEncryption =
    BoundedCanonical<bp_leg::LegEncryption<PallasA>, ConstSize<MAX_LEG_ENCRYPTION_SIZE>>;

pub type WrappedMediatorEncryption =
    BoundedCanonical<bp_leg::MediatorEncryption<PallasA>, ConstSize<MAX_MEDIATOR_ENCRYPTION_SIZE>>;

/// Represents an encrypted leg in the Dart BP protocol.  Stored onchain.
#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, PartialEq, Eq, TypeInfo)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "utoipa", schema(value_type = String, examples("0x0000000000000000000000000000000000000000000000000000000000000000"), format = Binary))]
pub struct LegEncrypted(WrappedLegEncryption);

/// Represents an encrypted mediator entry in the Dart BP protocol.  Stored onchain.
#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, PartialEq, Eq, TypeInfo)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "utoipa", schema(value_type = String, examples("0x0000000000000000000000000000000000000000000000000000000000000000"), format = Binary))]
pub struct MediatorEncryption(WrappedMediatorEncryption);

impl LegEncrypted {
    pub fn new(leg_enc: bp_leg::LegEncryption<PallasA>) -> Result<Self, Error> {
        Ok(Self(WrappedLegEncryption::wrap(&leg_enc)?))
    }

    /// Convert from the old LegEncryptionV0 format to the new LegEncryption format. The converted
    /// leg has identity `ct_s_prime` and `ct_r_prime`, so it decrypts but every affirmation proof
    /// for it is rejected.
    pub fn from_v0(&self) -> Result<(LegEncrypted, Option<AssetId>, usize), Error> {
        let (leg_enc_v0, leg_enc_v1) = self
            .0
            .convert_from::<bp_leg::old::LegEncryptionV0<PallasA>>()?;
        let asset_id = leg_enc_v0.asset_id();
        let mediator_count = leg_enc_v0.mediator_count();
        Ok((LegEncrypted::new(leg_enc_v1)?, asset_id, mediator_count))
    }

    pub fn decode(&self) -> Result<bp_leg::LegEncryption<PallasA>, Error> {
        self.0.decode()
    }

    /// Check if the asset ID of the leg is revealed.
    pub fn is_asset_id_revealed(&self) -> Result<bool, Error> {
        Ok(self.decode()?.is_asset_id_revealed())
    }

    /// Get the asset ID of the leg, if it is revealed. Returns `None` if the asset ID is encrypted.
    ///
    /// Auditors/Mediators can use this to filter legs based on the asset ID, if it is revealed.
    ///
    /// If the asset ID is encrypted, auditors/mediators will need to call `try_decrypt_with_key` to attempt decryption.
    pub fn asset_id(&self) -> Result<Option<AssetId>, Error> {
        let leg_enc = self.decode()?;
        Ok(leg_enc.asset_id())
    }

    pub fn mediator_count(&self) -> Result<usize, Error> {
        let leg_enc = self.decode()?;
        Ok(leg_enc.num_mediators())
    }

    pub fn mediator_encryption(
        &self,
        mediator_id: MediatorId,
    ) -> Result<MediatorEncryption, Error> {
        let leg_enc = self.decode()?;
        let mediator = leg_enc.mediator_encryption(mediator_id as usize)?;
        Ok(MediatorEncryption(WrappedMediatorEncryption::wrap(
            mediator,
        )?))
    }

    pub fn get_mediator_ids(&self) -> Result<Vec<MediatorId>, Error> {
        let leg_enc = self.decode()?;
        let mediators = (0..leg_enc.num_mediators())
            .map(|idx| idx as MediatorId)
            .collect();
        Ok(mediators)
    }

    /// The mediator affirmation keys of this leg, recovered with an asset encryption key: the
    /// mediators' account public keys in the leg's mediator order, or `None` when the leg holds
    /// no mediator entries (its asset ID is revealed).
    /// Errors with `NotAParty` when `keys` is not an asset encryption key of the leg at
    /// `key_index`, or `affirmation_key` is not one of its mediators. Errors when neither
    /// `key_index` nor `affirmation_key` is given.
    pub fn mediator_affirmation_keys(
        &self,
        keys: &EncryptionKeyPair,
        key_index: Option<usize>,
        affirmation_key: Option<&AccountPublicKey>,
    ) -> Result<Option<Vec<AccountPublicKey>>, Error> {
        let leg_enc = self.decode()?;
        let Some(entries) = &leg_enc.mediators else {
            return Ok(None);
        };
        let sk_inv = invert_secret_key(&keys.secret.0.0)?;
        let enc_index = match (key_index, affirmation_key) {
            (Some(idx), _) => {
                // Decrypt the asset ID at that index to ensure the key is valid for this leg.
                match leg_enc.decrypt_asset_id(
                    &sk_inv,
                    false,
                    idx,
                    dart_gens().leg_asset_value_gen().into_group(),
                    MAX_ASSET_ID,
                ) {
                    Ok(_) => idx,
                    Err(polymesh_dart_bp::Error::AssetIdNotInRange(_)) => {
                        return Err(Error::NotAParty);
                    }
                    Err(e) => return Err(e.into()),
                }
            }
            (None, Some(affirmation_key)) => {
                let ak = affirmation_key.get_affine()?;
                let mut found = None;
                for entry in entries {
                    if let Ok(idx) = entry.find_key_index_given_sk_inv(&sk_inv, &ak) {
                        found = Some(idx);
                        break;
                    }
                }
                found.ok_or(Error::NotAParty)?
            }
            (None, None) => {
                return Err(Error::NotAParty);
            }
        };
        if entries.is_empty() {
            return Ok(Some(Vec::new()));
        }
        let mut result = Vec::with_capacity(entries.len());
        for entry in entries {
            let ak = entry.affirmation_key_given_sk_inv(&sk_inv, enc_index)?;
            result.push(AccountPublicKey::from_affine(ak)?);
        }
        Ok(Some(result))
    }

    /// Attempt to decrypt the leg using the provided key pair and optional auditor/mediator key index.
    ///
    /// Every mediator entry is encrypted to every asset encryption key, so an encryption key alone
    /// doesn't identify a mediator.
    ///
    /// It is recommended to provide the `max_amount` limit to prevent excessive decryption time.
    ///
    /// Auditors and mediators can use the maximum total supply of the assets they are responsible for as the `max_amount` limit.
    ///
    /// This call is for auditors/mediators to attempt decryption of the leg using their keys.
    ///
    /// Investors should use `try_decrypt` instead.
    ///
    /// Errors with `NotAParty` when the key is not an auditor/mediator key of the leg, and with
    /// `AmountExceedsBound` when it is but the amount is above `max_amount`. A mediator match for
    /// `affirmation_key` overrides `key_index`, and then an asset-id above `max_asset_id` errors with
    /// `AssetIdExceedsBound`. Otherwise an asset-id above `max_asset_id` is reported as `NotAParty`.
    /// When the asset-id is revealed, only the amount identifies the key, so a failure is
    /// `NotAPartyOrAmountExceedsBound`.
    pub fn try_decrypt_with_key(
        &self,
        keys: &EncryptionKeyPair,
        key_index: Option<usize>,
        affirmation_key: Option<&AccountPublicKey>,
        max_asset_id: Option<AssetId>,
        max_amount: Option<Balance>,
    ) -> Result<(Leg, LegRole), Error> {
        let enc_gen = dart_gens().leg_asset_value_gen();
        let leg_enc = self.decode()?;
        let sk_inv = invert_secret_key(&keys.secret.0.0)?;

        let mediator = match affirmation_key {
            Some(affirmation_key) => {
                find_mediator_given_sk_inv(&leg_enc, &sk_inv, &affirmation_key.get_affine()?)
            }
            None => None,
        };

        let key_indices = match (mediator, key_index) {
            // Either key index was given or its learnt since its a mediator
            (Some((_, idx)), _) | (None, Some(idx)) => idx..idx + 1,
            // Look in all possible encryptions
            (None, None) => 0..leg_enc.eph_pk_enc_keys.len(),
        };

        // Since asset-id is decrypted first, decrypting the asset-id encryption successfully in a hidden
        // asset id leg means the key is correct. Mediator entries exist only for hidden asset-id legs.
        let amount_identifies_key = !leg_enc.is_asset_id_revealed();
        let mut amount_not_in_range = None;
        for idx in key_indices {
            let (sender, receiver, asset_id, amount) = match leg_enc
                .decrypt_given_key_with_limits_given_sk_inv(
                    &sk_inv,
                    false,
                    idx,
                    enc_gen,
                    max_asset_id,
                    max_amount,
                ) {
                Ok(decrypted) => decrypted,
                Err(polymesh_dart_bp::Error::AssetIdNotInRange(max)) => {
                    if mediator.is_some() {
                        return Err(Error::AssetIdExceedsBound(max));
                    }
                    continue;
                }
                Err(polymesh_dart_bp::Error::AmountNotInRange(max)) => {
                    if amount_identifies_key {
                        return Err(Error::AmountExceedsBound(max));
                    } else {
                        amount_not_in_range = Some(max);
                        continue;
                    }
                }
                Err(e) => return Err(e.into()),
            };
            let leg_role = match mediator {
                Some((med_idx, _)) => LegRole::mediator(med_idx as u8),
                None => LegRole::auditor(idx as u8),
            };
            return Ok((
                Leg {
                    sender: EncryptionPublicKey::from_affine(sender)?,
                    receiver: EncryptionPublicKey::from_affine(receiver)?,
                    asset_id, // TODO: Make it Option, need to change Leg then
                    amount,
                },
                leg_role,
            ));
        }
        Err(match amount_not_in_range {
            Some(max) => Error::NotAPartyOrAmountExceedsBound(max),
            None => Error::NotAParty,
        })
    }

    /// Try to decrypt the leg as either sender or receiver.
    ///
    /// The role is settled first with two scalar multiplications rather than by attempting one role
    /// and falling back on its error: a wrong-role attempt on a leg with a revealed asset-id runs
    /// the discrete-log solver over the whole balance range on a garbage point.
    ///
    /// Auditors and mediators should use `try_decrypt_with_key` instead.
    #[deprecated(
        since = "1.1.0",
        note = "use `try_decrypt_partial`, which reports errors and decrypts legs that hide the counterparty"
    )]
    pub fn try_decrypt(&self, keys: &AccountKeys) -> Option<(Leg, LegRole)> {
        let (leg, role) = self.try_decrypt_partial(keys).ok()??;
        Some((leg.try_into().ok()?, role))
    }

    /// Try to decrypt the leg as either sender or receiver, returning a [`DecryptedLeg`] where the
    /// sender or receiver key is `None` when it is hidden from the decrypting party.
    ///
    /// The role is settled first with two scalar multiplications rather than by attempting one role
    /// and falling back on its error: a wrong-role attempt on a leg with a revealed asset-id runs
    /// the discrete-log solver over the whole balance range on a garbage point.
    ///
    /// Auditors and mediators should use `try_decrypt_with_key` instead. Returns `None` when `keys`
    /// is neither the sender nor the receiver. Errors when the leg or `keys` cannot be decoded, or
    /// when the leg fails to decrypt for the identified role.
    ///
    /// When `keys` is both the sender and the receiver, the role is [`LegRole::sender`] and both
    /// `sender` and `receiver` of the returned leg are `keys`' encryption public key, whatever the
    /// leg's visibility.
    pub fn try_decrypt_partial(
        &self,
        keys: &AccountKeys,
    ) -> Result<Option<(DecryptedLeg, LegRole)>, Error> {
        let leg_enc = &self.decode()?;
        let pk_enc = keys.enc.public.get_affine()?;
        let role = match leg_enc.identify_role(&keys.enc.secret.0.0, pk_enc)? {
            Some(bp_leg::Role::Sender | bp_leg::Role::Both) => LegRole::sender(),
            Some(bp_leg::Role::Receiver) => LegRole::receiver(),
            None => return Ok(None),
        };
        Ok(Some((
            Self::decrypt_decoded_partial(leg_enc, role, keys)?,
            role,
        )))
    }

    /// Check if the given key corresponds to a party in this leg. A key that is both the sender and
    /// the receiver is reported as [`LegRole::sender`].
    ///
    /// Investors should:
    /// - Set `is_investor` to `true`.
    /// - `max_asset_id` and `auditor_check` should be `None`.
    ///
    /// Mediators and auditors should:
    /// - Set `is_investor` to `false`.
    /// - Provide the appropriate `max_asset_id` and `auditor_check` values.
    ///
    /// If `key` is used as both an investor and an auditor:
    /// - Set `is_investor` to `true` to check the investor role.
    /// - Provide the appropriate `max_asset_id` and `auditor_check` values for the auditor role.
    ///
    /// The `auditor_check` closure is used to filter asset IDs the auditor isn't interested in.  The closure should return `Some(balance)` if the auditor wants to check the asset ID, or `None` otherwise.
    /// If possible the auditor check closure should return the asset's total supply as the `Balance` value for faster decryption.
    pub fn is_party<F: Fn(&AssetId) -> Option<Balance>>(
        &self,
        key: &EncryptionKeyPair,
        is_investor: bool,
        max_asset_id: Option<AssetId>,
        auditor_check: Option<F>,
    ) -> Result<Option<LegRole>, Error> {
        let leg_enc = self.decode()?;

        if is_investor {
            let pk_enc = key.public.get_affine()?;
            match leg_enc.identify_role(&key.secret.0.0, pk_enc)? {
                Some(bp_leg::Role::Sender | bp_leg::Role::Both) => {
                    return Ok(Some(LegRole::sender()));
                }
                Some(bp_leg::Role::Receiver) => return Ok(Some(LegRole::receiver())),
                None => {}
            }
        }

        if let Some(auditor_check) = auditor_check {
            let sk_enc_inv = key
                .secret
                .0
                .0
                .inverse()
                .ok_or_else(|| Error::LegDecryptionError("Inverse failed".into()))?;
            let sk_enc_inv = Zeroizing::new(sk_enc_inv);

            let enc_gen = dart_gens().leg_asset_value_gen().into_group();

            let num_enc_keys = leg_enc.eph_pk_enc_keys.len();

            if let Some(asset_id) = leg_enc.asset_id() {
                // The asset ID is revealed, so we have to try decrypting the leg `amount`.
                if let Some(balance) = auditor_check(&asset_id) {
                    for key_idx in 0..num_enc_keys {
                        if leg_enc
                            .decrypt_amount(&sk_enc_inv, false, key_idx, enc_gen, balance)
                            .is_ok()
                        {
                            return Ok(Some(LegRole::auditor(key_idx as u8)));
                        }
                    }
                } else {
                    // The auditor is not interested in this asset ID.
                    return Ok(None);
                }
            } else {
                let max_asset_id = max_asset_id.unwrap_or(MAX_ASSET_ID);
                // The asset ID is not revealed, so we need to try decrypting the asset ID.
                for key_idx in 0..num_enc_keys {
                    if leg_enc
                        .decrypt_asset_id(&sk_enc_inv, false, key_idx, enc_gen, max_asset_id)
                        .is_ok()
                    {
                        return Ok(Some(LegRole::auditor(key_idx as u8)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Decrypt the leg using the provided role and account keys.  Only use this if the role is known.
    ///
    /// Senders/receivers should use `try_decrypt` instead.
    /// Auditors/mediators should use `try_decrypt_with_key` instead.
    #[deprecated(
        since = "1.1.0",
        note = "use `decrypt_partial`, which decrypts legs that hide the counterparty"
    )]
    pub fn decrypt(&self, role: LegRole, keys: &AccountKeys) -> Result<Leg, Error> {
        Self::decrypt_decoded_partial(&self.decode()?, role, keys)?.try_into()
    }

    /// Decrypt the leg using the provided role and account keys, returning a [`DecryptedLeg`]
    /// where the sender or receiver key is `None` when hidden from the decrypting party.
    ///
    /// Only use this if the role is known.
    /// Senders/receivers should use `try_decrypt_partial` instead.
    /// Auditors/mediators should use `try_decrypt_with_key` instead.
    pub fn decrypt_partial(
        &self,
        role: LegRole,
        keys: &AccountKeys,
    ) -> Result<DecryptedLeg, Error> {
        Self::decrypt_decoded_partial(&self.decode()?, role, keys)
    }

    /// Errors with `LegDecryptionError` when the leg hides the counterparty from the sender or
    /// receiver. `decrypt_decoded_partial` returns such a leg with the hidden key as `None`.
    #[deprecated(
        since = "1.1.0",
        note = "use `decrypt_decoded_partial`, which decrypts legs that hide the counterparty"
    )]
    pub fn decrypt_decoded(
        leg_enc: &bp_leg::LegEncryption<PallasA>,
        role: LegRole,
        keys: &AccountKeys,
    ) -> Result<Leg, Error> {
        Self::decrypt_decoded_partial(leg_enc, role, keys)?.try_into()
    }

    /// Decrypts a decoded leg for `role`. The sender or receiver key is `None` when the leg hides
    /// it from the decrypting receiver or sender, unless `keys` is both the sender and the receiver,
    /// in which case both are `keys`' encryption public key.
    pub fn decrypt_decoded_partial(
        leg_enc: &bp_leg::LegEncryption<PallasA>,
        role: LegRole,
        keys: &AccountKeys,
    ) -> Result<DecryptedLeg, Error> {
        let enc_gen = dart_gens().leg_asset_value_gen();
        let (sender, receiver, asset_id, amount) = match role {
            LegRole {
                kind: LegRoleKind::Sender,
                ..
            } => {
                let (sender, receiver, asset_id, amount) =
                    leg_enc.decrypt_as_sender(&keys.enc.secret.0.0, enc_gen)?;
                let receiver = match receiver {
                    Some(receiver) => Some(receiver),
                    None => Self::own_enc_key_if_both(leg_enc, keys)?,
                };
                (Some(sender), receiver, asset_id, amount)
            }
            LegRole {
                kind: LegRoleKind::Receiver,
                ..
            } => {
                let (sender, receiver, asset_id, amount) =
                    leg_enc.decrypt_as_receiver(&keys.enc.secret.0.0, enc_gen)?;
                let sender = match sender {
                    Some(sender) => Some(sender),
                    None => Self::own_enc_key_if_both(leg_enc, keys)?,
                };
                (sender, Some(receiver), asset_id, amount)
            }
            LegRole {
                kind: LegRoleKind::Auditor,
                index: Some(idx),
            } => {
                let (sender, receiver, asset_id, amount) = leg_enc.decrypt_given_key(
                    &keys.enc.secret.0.0,
                    false,
                    idx as usize,
                    enc_gen,
                )?;
                (Some(sender), Some(receiver), asset_id, amount)
            }
            LegRole {
                kind: LegRoleKind::Mediator,
                index: Some(idx),
            } => {
                let (sender, receiver, asset_id, amount) = match leg_enc.mediators.as_ref() {
                    Some(med_enc) => {
                        let med_enc = med_enc.get(idx as usize).ok_or_else(|| {
                            Error::LegDecryptionError(format!(
                                "Mediator encryption not found for index {}",
                                idx
                            ))
                        })?;
                        // The mediator's entry is encrypted to every asset encryption key. The index
                        // of the one it holds is found by trial decryption.
                        let i = med_enc.find_key_index(
                            &keys.enc.secret.0.0,
                            &keys.acct.public.get_affine()?,
                        )?;
                        leg_enc.decrypt_given_key(&keys.enc.secret.0.0, false, i, enc_gen)?
                    }
                    // A leg with a revealed asset-id has no mediator entry, so the mediator reads it
                    // with its encryption key like an auditor.
                    None => {
                        let mut decrypted = None;
                        for i in 0..leg_enc.eph_pk_enc_keys.len() {
                            if let Ok(res) =
                                leg_enc.decrypt_given_key(&keys.enc.secret.0.0, false, i, enc_gen)
                            {
                                decrypted = Some(res);
                                break;
                            }
                        }
                        decrypted.ok_or_else(|| {
                            Error::LegDecryptionError(
                                "Failed to decrypt leg with mediator's encryption key".to_string(),
                            )
                        })?
                    }
                };
                (Some(sender), Some(receiver), asset_id, amount)
            }
            _ => {
                return Err(Error::LegDecryptionError(
                    "Invalid role for leg decryption".to_string(),
                ));
            }
        };
        Ok(DecryptedLeg {
            sender: sender.map(EncryptionPublicKey::from_affine).transpose()?,
            receiver: receiver.map(EncryptionPublicKey::from_affine).transpose()?,
            asset_id,
            amount,
        })
    }

    /// `(mediator index, encryption key index)` of the mediator entry that encrypts
    /// `affirmation_key` for `keys`, or `None` when `keys` is not a mediator of the leg.
    pub fn find_mediator(
        &self,
        keys: &EncryptionKeyPair,
        affirmation_key: &AccountPublicKey,
    ) -> Result<Option<(usize, usize)>, Error> {
        Ok(find_mediator_given_sk_inv(
            &self.decode()?,
            &*invert_secret_key(&keys.secret.0.0)?,
            &affirmation_key.get_affine()?,
        ))
    }

    fn own_enc_key_if_both(
        leg_enc: &bp_leg::LegEncryption<PallasA>,
        keys: &AccountKeys,
    ) -> Result<Option<PallasA>, Error> {
        let pk_enc = keys.enc.public.get_affine()?;
        let role = leg_enc.identify_role(&keys.enc.secret.0.0, pk_enc)?;
        Ok((role == Some(bp_leg::Role::Both)).then_some(pk_enc))
    }
}

impl MediatorEncryption {
    pub fn new(mediators_enc: bp_leg::MediatorEncryption<PallasA>) -> Result<Self, Error> {
        Ok(Self(WrappedMediatorEncryption::wrap(&mediators_enc)?))
    }

    pub fn decode(&self) -> Result<bp_leg::MediatorEncryption<PallasA>, Error> {
        self.0.decode()
    }
}

/// `(mediator index, encryption key index)` of the mediator entry that encrypts `affirmation_key`
/// for the encryption secret key `sk_inv^{-1}`.
fn find_mediator_given_sk_inv(
    leg_enc: &bp_leg::LegEncryption<PallasA>,
    sk_inv: &PallasScalar,
    affirmation_key: &PallasA,
) -> Option<(usize, usize)> {
    leg_enc
        .mediators
        .as_ref()?
        .iter()
        .enumerate()
        .find_map(|(med_idx, m)| {
            m.find_key_index_given_sk_inv(sk_inv, affirmation_key)
                .ok()
                .map(|key_idx| (med_idx, key_idx))
        })
}
