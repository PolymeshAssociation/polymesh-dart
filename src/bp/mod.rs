use ark_ec::AffineRepr;
#[cfg(feature = "host_proofs")]
use ark_ec::{CurveConfig, CurveGroup};
use ark_ff::{
    PrimeField,
    field_hashers::{DefaultFieldHasher, HashToField},
};
#[cfg(feature = "host_proofs")]
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
#[cfg(feature = "host_proofs")]
use ark_std::vec::Vec;

use blake2::Blake2b512;
use bounded_collections::Get;
#[cfg(feature = "host_proofs")]
use bulletproofs::hash_to_curve_pasta::hash_to_pallas;
use codec::{Decode, DecodeWithMemTracking, Encode};
#[cfg(feature = "host_proofs")]
use digest::Digest;
#[cfg(feature = "host_proofs")]
use polymesh_dart_bp::poseidon_impls::poseidon_2::{
    Poseidon2Params, params::pallas::new_poseidon2_params_for_2_1_hashing,
};
use polymesh_dart_common::{
    MAX_ACCOUNT_ASSET_REG_PROOFS, MAX_ASSET_AUDITORS, MAX_ASSET_ENC_KEYS, MAX_ASSET_MEDIATORS,
    MAX_BATCHED_PROOFS, MAX_FEE_ACCOUNT_REG_PROOFS, MAX_FEE_ACCOUNT_TOPUP_PROOFS,
    MAX_INNER_PROOF_SIZE, MAX_KEY_DISTRIBUTION_RECIPIENTS, MAX_KEYS_PER_REG_PROOF,
    MAX_PUBLIC_ENC_KEYS, MEMO_MAX_LENGTH, SETTLEMENT_MAX_LEGS,
};
use scale_info::TypeInfo;

#[cfg(all(feature = "sqlx", feature = "host_proofs"))]
pub mod sqlx_impl;

pub mod encode;
pub use encode::{BoundedCanonical, CompressedAffine, WrappedCanonical};

#[cfg(feature = "host_proofs")]
mod account;
#[cfg(feature = "host_proofs")]
pub use account::*;

#[cfg(feature = "host_proofs")]
mod asset;
#[cfg(feature = "host_proofs")]
pub use asset::*;

#[cfg(feature = "host_proofs")]
mod batched;
#[cfg(feature = "host_proofs")]
pub use batched::*;

#[cfg(feature = "host_proofs")]
mod leg;
#[cfg(feature = "host_proofs")]
pub use leg::*;

#[cfg(feature = "host_proofs")]
mod keys;
#[cfg(feature = "host_proofs")]
pub use keys::*;

#[cfg(feature = "host_proofs")]
mod fee;
#[cfg(feature = "host_proofs")]
pub mod key_distribution_proof;

#[cfg(feature = "host_proofs")]
pub mod account_reg_split;
#[cfg(feature = "host_proofs")]
pub mod affirmation_proofs;
#[cfg(feature = "host_proofs")]
pub use affirmation_proofs::*;
pub mod auth_proofs;
#[cfg(feature = "host_proofs")]
pub mod fee_split;
#[cfg(feature = "host_proofs")]
pub use fee_split::*;
pub mod device;
pub mod key_reg_split;
#[cfg(feature = "host_proofs")]
pub mod mint_split;
pub mod split_types;

pub const BATCHED_PROOFS_CTX: &[u8] = b"polymesh-dart-batched";
pub const INSTANT_SETTLEMENT_CTX: &[u8] = b"polymesh-dart-instant-settlement";

pub const CONTEXT_SEPARATOR_LABEL: &[u8; 17] = b"context-separator";

#[cfg(feature = "host_proofs")]
pub fn compose_ctx(ctx: &[u8], operation_ctx: &[u8]) -> Vec<u8> {
    if ctx.is_empty() {
        operation_ctx.to_vec()
    } else {
        (ctx, CONTEXT_SEPARATOR_LABEL, operation_ctx).encode()
    }
}

#[cfg(feature = "host_proofs")]
use crate::curve_tree::{
    AccountTreeConfig, AssetTreeConfig, CompressedLeafValue, CurveTreeConfig, CurveTreeLookup,
    CurveTreeParameters, CurveTreePath, FeeAccountTreeConfig, ValidateCurveTreeRoot,
    get_asset_commitment_parameters,
};
#[cfg(feature = "host_proofs")]
use crate::*;
#[cfg(feature = "host_proofs")]
pub use fee::*;
#[cfg(feature = "host_proofs")]
use polymesh_dart_bp::account::state::AccountCommitmentKeyTrait;

/// Creates a ChaCha20Rng seeded directly from a 32-byte array.
#[cfg(any(test, feature = "host_proofs"))]
pub(crate) fn rng_from_seed(seed: [u8; 32]) -> rand_chacha::ChaCha20Rng {
    use rand_core::SeedableRng as _;
    rand_chacha::ChaCha20Rng::from_seed(seed)
}

/// `Send + Sync` with the `parallel` feature, otherwise implemented by every type.
#[cfg(feature = "parallel")]
pub trait MaybeSendSync: Send + Sync {}
#[cfg(feature = "parallel")]
impl<T: Send + Sync> MaybeSendSync for T {}

/// `Send + Sync` with the `parallel` feature, otherwise implemented by every type.
#[cfg(not(feature = "parallel"))]
pub trait MaybeSendSync {}
#[cfg(not(feature = "parallel"))]
impl<T> MaybeSendSync for T {}

/// Draws `count` ChaCha20Rngs from `rng`, each seeded with 32 fresh bytes, so items processed in
/// parallel get independent streams and `rng` advances past them.
#[cfg(feature = "host_proofs")]
pub(crate) fn reseed_rngs<R: rand_core::RngCore + rand_core::CryptoRng>(
    rng: &mut R,
    count: usize,
) -> Vec<rand_chacha::ChaCha20Rng> {
    (0..count)
        .map(|_| {
            let mut seed = [0u8; 32];
            rng.fill_bytes(&mut seed);
            rng_from_seed(seed)
        })
        .collect()
}

/// Creates a ChaCha20Rng from a string seed by hashing it with Blake2s256.
#[cfg(feature = "host_proofs")]
pub(crate) fn rng_from_seed_str(seed: &str) -> rand_chacha::ChaCha20Rng {
    use blake2::Blake2s256;
    use digest::Digest as _;
    rng_from_seed(Blake2s256::digest(seed.as_bytes()).into())
}

/// Use `GetExtra` as the trait bounds for pallet `Config` parameters
/// that will be used for bounded collections.
pub trait GetExtra<T>:
    Get<T> + Clone + core::fmt::Debug + Default + PartialEq + Eq + Send + Sync + 'static
{
}

/// ConstSize type wrapper.
///
/// This allows the use of Bounded collections in extrinsic parameters.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct ConstSize<const T: u32>;

impl<const T: u32> Get<u32> for ConstSize<T> {
    fn get() -> u32 {
        T
    }
}

impl<const T: u32> GetExtra<u32> for ConstSize<T> {}

pub trait DartLimits:
    Clone
    + Copy
    + Sized
    + PartialEq
    + Eq
    + core::fmt::Debug
    + Encode
    + Decode
    + DecodeWithMemTracking
    + TypeInfo
    + Send
    + Sync
    + 'static
{
    /// The maximum number of keys in an account registration proof.
    type MaxKeysPerRegProof: GetExtra<u32>;

    /// The maximum number of recipients in a key distribution proof.
    type MaxKeyDistributionRecipients: GetExtra<u32>;

    /// The maximum number of proofs in a single batched proof.
    type MaxBatchedProofs: GetExtra<u32>;

    /// The maximum number of fee account registration proofs in a single transaction.
    type MaxFeeAccountRegProofs: GetExtra<u32>;

    /// The maximum number of fee account topup proofs in a single transaction.
    type MaxFeeAccountTopupProofs: GetExtra<u32>;

    /// The maximum number of account asset registration proofs in a single transaction.
    type MaxAccountAssetRegProofs: GetExtra<u32>;

    /// The maximum number of legs in a settlement.
    type MaxSettlementLegs: GetExtra<u32>;

    /// The maximum settlement memo length.
    type MaxSettlementMemoLength: GetExtra<u32>;

    /// The maximum number of asset auditors.
    type MaxAssetAuditors: GetExtra<u32>;

    /// The maximum number of asset mediators.
    type MaxAssetMediators: GetExtra<u32>;

    /// The maximum number of asset encryption keys (for both auditors and mediators) in the asset state.
    type MaxAssetEncryptionKeys: GetExtra<u32>;

    /// The maximum number of creator-provided, always-revealed public encryption keys in a leg.
    type MaxPublicEncKeys: GetExtra<u32>;

    /// The maximum inner proof size.
    type MaxInnerProofSize: GetExtra<u32>;
}

impl DartLimits for () {
    type MaxKeysPerRegProof = ConstSize<500>;
    type MaxKeyDistributionRecipients = ConstSize<MAX_KEY_DISTRIBUTION_RECIPIENTS>;
    type MaxBatchedProofs = ConstSize<MAX_BATCHED_PROOFS>;
    type MaxFeeAccountRegProofs = ConstSize<MAX_FEE_ACCOUNT_REG_PROOFS>;
    type MaxFeeAccountTopupProofs = ConstSize<MAX_FEE_ACCOUNT_TOPUP_PROOFS>;
    type MaxAccountAssetRegProofs = ConstSize<200>;
    type MaxSettlementLegs = ConstSize<SETTLEMENT_MAX_LEGS>;
    type MaxSettlementMemoLength = ConstSize<MEMO_MAX_LENGTH>;
    type MaxAssetAuditors = ConstSize<MAX_ASSET_AUDITORS>;
    type MaxAssetMediators = ConstSize<MAX_ASSET_MEDIATORS>;
    type MaxAssetEncryptionKeys = ConstSize<MAX_ASSET_ENC_KEYS>;
    type MaxPublicEncKeys = ConstSize<MAX_PUBLIC_ENC_KEYS>;
    type MaxInnerProofSize = ConstSize<MAX_INNER_PROOF_SIZE>;
}

#[derive(Debug, Clone, Copy, Encode, Decode, DecodeWithMemTracking, TypeInfo, PartialEq, Eq)]
pub struct PolymeshLimits;

impl DartLimits for PolymeshLimits {
    type MaxKeysPerRegProof = ConstSize<MAX_KEYS_PER_REG_PROOF>;
    type MaxKeyDistributionRecipients = ConstSize<MAX_KEY_DISTRIBUTION_RECIPIENTS>;
    type MaxBatchedProofs = ConstSize<MAX_BATCHED_PROOFS>;
    type MaxFeeAccountRegProofs = ConstSize<MAX_FEE_ACCOUNT_REG_PROOFS>;
    type MaxFeeAccountTopupProofs = ConstSize<MAX_FEE_ACCOUNT_TOPUP_PROOFS>;
    type MaxAccountAssetRegProofs = ConstSize<MAX_ACCOUNT_ASSET_REG_PROOFS>;
    type MaxSettlementLegs = ConstSize<SETTLEMENT_MAX_LEGS>;
    type MaxSettlementMemoLength = ConstSize<MEMO_MAX_LENGTH>;
    type MaxAssetAuditors = ConstSize<MAX_ASSET_AUDITORS>;
    type MaxAssetMediators = ConstSize<MAX_ASSET_MEDIATORS>;
    type MaxAssetEncryptionKeys = ConstSize<MAX_ASSET_ENC_KEYS>;
    type MaxPublicEncKeys = ConstSize<MAX_PUBLIC_ENC_KEYS>;
    type MaxInnerProofSize = ConstSize<MAX_INNER_PROOF_SIZE>;
}

pub type LeafIndex = u64;
pub type TreeIndex = u8;
pub type NodeLevel = u8;
pub type NodeIndex = LeafIndex;
pub type ChildIndex = LeafIndex;

pub type PallasParameters = ark_pallas::PallasConfig;
pub type PallasA = ark_pallas::Affine;
pub type PallasScalar = <PallasA as AffineRepr>::ScalarField;

#[cfg(feature = "host_proofs")]
pub type VestaParameters = ark_vesta::VestaConfig;
#[cfg(feature = "host_proofs")]
pub type VestaA = ark_vesta::Affine;
#[cfg(feature = "host_proofs")]
pub type VestaScalar = <VestaA as AffineRepr>::ScalarField;

pub const ACCOUNT_IDENTITY_LABEL: &[u8; 16] = b"account-identity";
pub(crate) fn hash_identity<F: PrimeField>(did: &[u8]) -> F {
    let hasher = <DefaultFieldHasher<Blake2b512> as HashToField<F>>::new(ACCOUNT_IDENTITY_LABEL);
    let r = hasher.hash_to_field::<1>(&did);
    r[0]
}

/// Constants that are hashed to generate the generators for the Dart BP protocol.
pub const DART_GEN_DOMAIN: &'static [u8] = b"polymesh-dart-generators";
pub const DART_GEN_ACCOUNT_KEY: &'static [u8] = b"polymesh-dart-account-key";
pub const DART_GEN_ASSET_KEY: &'static [u8] = b"polymesh-dart-asset-key";
pub const DART_GEN_ENC_KEY: &'static [u8] = b"polymesh-dart-pk-enc";

#[cfg(all(feature = "std", feature = "host_proofs"))]
lazy_static::lazy_static! {
    pub static ref DART_GENS: DartBPGenerators = DartBPGenerators::new(DART_GEN_DOMAIN);

    pub static ref POSEIDON_PARAMS: PoseidonParameters = PoseidonParameters::new().expect("Failed to create Poseidon parameters");
}

#[cfg(all(feature = "std", feature = "host_proofs"))]
pub fn set_dart_gens(_gens: DartBPGenerators) {}

#[cfg(all(feature = "std", feature = "host_proofs"))]
pub fn reset_dart_gens() {}

#[cfg(all(feature = "std", feature = "host_proofs"))]
pub fn loaded_dart_gens() -> bool {
    // We can't check if the lazy_static generators have been loaded yet without causing the to be loaded, so we just return
    true
}

#[cfg(all(feature = "std", feature = "host_proofs"))]
pub fn dart_gens() -> &'static DartBPGenerators {
    &DART_GENS
}

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
static mut DART_GENS: Option<DartBPGenerators> = None;

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
#[allow(static_mut_refs)]
pub fn set_dart_gens(gens: DartBPGenerators) {
    unsafe {
        DART_GENS = Some(gens);
    }
}

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
#[allow(static_mut_refs)]
pub fn reset_dart_gens() {
    unsafe {
        DART_GENS = None;
    }
}

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
#[allow(static_mut_refs)]
pub fn loaded_dart_gens() -> bool {
    unsafe { DART_GENS.is_some() }
}

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
#[allow(static_mut_refs)]
pub fn dart_gens() -> &'static DartBPGenerators {
    unsafe {
        if DART_GENS.is_none() {
            set_dart_gens(DartBPGenerators::new(DART_GEN_DOMAIN));
        }
        DART_GENS.as_ref().unwrap()
    }
}

#[cfg(all(feature = "std", feature = "host_proofs"))]
pub fn set_poseidon_params(_params: PoseidonParameters) {}

#[cfg(all(feature = "std", feature = "host_proofs"))]
pub fn reset_poseidon_params() {}

#[cfg(all(feature = "std", feature = "host_proofs"))]
pub fn poseidon_params() -> &'static PoseidonParameters {
    &POSEIDON_PARAMS
}

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
static mut POSEIDON_PARAMS: Option<PoseidonParameters> = None;

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
#[allow(static_mut_refs)]
pub fn set_poseidon_params(params: PoseidonParameters) {
    unsafe {
        POSEIDON_PARAMS = Some(params);
    }
}

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
#[allow(static_mut_refs)]
pub fn reset_poseidon_params() {
    unsafe {
        POSEIDON_PARAMS = None;
    }
}

#[cfg(all(not(feature = "std"), feature = "host_proofs"))]
#[allow(static_mut_refs)]
pub fn poseidon_params() -> &'static PoseidonParameters {
    unsafe {
        if POSEIDON_PARAMS.is_none() {
            set_poseidon_params(
                PoseidonParameters::new().expect("Failed to create Poseidon parameters"),
            );
        }
        POSEIDON_PARAMS.as_ref().unwrap()
    }
}

#[cfg(feature = "host_proofs")]
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct PoseidonParameters {
    pub params: Poseidon2Params<PallasScalar>,
}

#[cfg(feature = "host_proofs")]
impl PoseidonParameters {
    pub fn new() -> Result<Self, Error> {
        Ok(Self {
            params: new_poseidon2_params_for_2_1_hashing()?,
        })
    }
}

#[cfg(feature = "host_proofs")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct AccountCommitmentKey {
    pub sk_gen: PallasA,
    pub balance_gen: PallasA,
    pub counter_gen: PallasA,
    pub asset_id_gen: PallasA,
    pub rho_gen: PallasA,
    pub current_rho_gen: PallasA,
    pub randomness_gen: PallasA,
    pub current_randomness_gen: PallasA,
    pub identity_gen: PallasA,
    pub sk_enc_gen: PallasA,
}

#[cfg(feature = "host_proofs")]
impl AccountCommitmentKey {
    /// Create a new account commitment key
    pub fn new<D: Digest>(label: &[u8], sk_gen: PallasA, enc_key_gen: PallasA) -> Self {
        let balance_gen = hash_to_pallas(label, b" : balance_gen").into_affine();
        let counter_gen = hash_to_pallas(label, b" : counter_gen").into_affine();
        let asset_id_gen = hash_to_pallas(label, b" : asset_id_gen").into_affine();
        let rho_gen = hash_to_pallas(label, b" : rho_gen").into_affine();
        let current_rho_gen = hash_to_pallas(label, b" : current_rho_gen").into_affine();
        let randomness_gen = hash_to_pallas(label, b" : randomness_gen").into_affine();
        let current_randomness_gen =
            hash_to_pallas(label, b" : current_randomness_gen").into_affine();
        let identity_gen = hash_to_pallas(label, b" : identity_gen").into_affine();
        let sk_enc_gen = enc_key_gen;

        Self {
            sk_gen,
            balance_gen,
            counter_gen,
            asset_id_gen,
            rho_gen,
            current_rho_gen,
            randomness_gen,
            current_randomness_gen,
            identity_gen,
            sk_enc_gen,
        }
    }
}

#[cfg(feature = "host_proofs")]
impl AccountCommitmentKeyTrait<PallasA> for AccountCommitmentKey {
    fn sk_gen(&self) -> PallasA {
        self.sk_gen
    }

    fn balance_gen(&self) -> PallasA {
        self.balance_gen
    }

    fn counter_gen(&self) -> PallasA {
        self.counter_gen
    }

    fn asset_id_gen(&self) -> PallasA {
        self.asset_id_gen
    }

    fn rho_gen(&self) -> PallasA {
        self.rho_gen
    }

    fn current_rho_gen(&self) -> PallasA {
        self.current_rho_gen
    }

    fn randomness_gen(&self) -> PallasA {
        self.randomness_gen
    }

    fn current_randomness_gen(&self) -> PallasA {
        self.current_randomness_gen
    }

    fn id_gen(&self) -> PallasA {
        self.identity_gen
    }

    fn sk_enc_gen(&self) -> PallasA {
        self.sk_enc_gen
    }
}

/// The generators for the Dart BP protocol.
#[cfg(feature = "host_proofs")]
#[derive(Clone, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct DartBPGenerators {
    sig_key_gen: PallasA,
    enc_key_gen: PallasA,
    account_comm_key: AccountCommitmentKey,
    leg_asset_value_gen: PallasA,
    force_transfer_enc_gen: PallasA,
}

#[cfg(feature = "host_proofs")]
impl DartBPGenerators {
    /// Creates a new instance of `DartBPGenerators` by generating the necessary generators.
    pub fn new(label: &[u8]) -> Self {
        let sig_key_gen = hash_to_pallas(label, b" : sig_key_gen").into_affine();
        let enc_key_gen = hash_to_pallas(label, b" : enc_key_gen").into_affine();

        let account_comm_key =
            AccountCommitmentKey::new::<Blake2b512>(DART_GEN_ACCOUNT_KEY, sig_key_gen, enc_key_gen);

        let leg_asset_value_gen = hash_to_pallas(label, b" : leg_asset_value_gen").into_affine();
        let force_transfer_enc_gen =
            hash_to_pallas(label, b" : force_transfer_enc_gen").into_affine();

        Self {
            sig_key_gen,
            enc_key_gen,
            account_comm_key,
            leg_asset_value_gen,
            force_transfer_enc_gen,
        }
    }

    /// Returns the generators for account state commitments.
    pub fn account_comm_key(&self) -> AccountCommitmentKey {
        self.account_comm_key
    }

    pub fn sig_key_gen(&self) -> PallasA {
        self.sig_key_gen
    }

    pub fn enc_key_gen(&self) -> PallasA {
        self.enc_key_gen
    }

    pub fn leg_asset_value_gen(&self) -> PallasA {
        self.leg_asset_value_gen
    }

    /// Generator used to encrypt the rho/randomness chunks for the issuer's force-transfer key `pk_T`.
    pub fn force_transfer_enc_gen(&self) -> PallasA {
        self.force_transfer_enc_gen
    }
}

/// Builds the `(pk_T, sk_enc_gen, force_transfer_enc_gen)` tuple expected by the inner BP registration API.
#[cfg(feature = "host_proofs")]
pub(crate) fn force_transfer_encryption_params(
    pk_t: Option<EncryptionPublicKey>,
) -> Result<Option<(PallasA, PallasA, PallasA)>, Error> {
    pk_t.map(|pk| -> Result<_, Error> {
        let gens = dart_gens();
        Ok((
            pk.get_affine()?,
            gens.account_comm_key().sk_enc_gen(),
            gens.force_transfer_enc_gen(),
        ))
    })
    .transpose()
}

#[cfg(feature = "host_proofs")]
pub(crate) fn try_block_number<T: TryInto<BlockNumber>>(
    block_number: T,
) -> Result<BlockNumber, Error> {
    block_number
        .try_into()
        .map_err(|_| Error::CurveTreeBlockNumberNotFound)
}

#[cfg(all(test, feature = "host_proofs"))]
mod tests {
    use super::*;
    use crate::account_reg_split::AccountRegHostProtocol;
    use crate::affirmation_proofs::{
        InstantReceiverAffirmationHostProtocol, InstantSenderAffirmationHostProtocol,
        ReceiverAffirmationHostProtocol, ReceiverClaimHostProtocol,
        ReceiverRevertAffirmationHostProtocol, SenderAffirmationHostProtocol,
        SenderCounterUpdateHostProtocol, SenderRevertAffirmationHostProtocol,
    };
    use crate::auth_proofs::{
        AuthSigningKey, AuthSigningKeys, create_affirmation_auth_proof,
        create_fee_account_auth_proof, create_fee_account_registration_auth_proof,
        create_fee_account_registration_auth_proof_given_randomness, create_fee_payment_auth_proof,
        create_mint_auth_proof, create_registration_auth_proof,
        create_registration_auth_proof_given_randomness, derive_account_randomness,
        derive_fee_account_randomness,
    };
    use crate::curve_tree::ProverCurveTree;
    use crate::fee_split::{FeePaymentHostProtocol, FeeRegHostProtocol, FeeTopupHostProtocol};
    use crate::split_types::{
        AccountRandomnessDeviceRequest, AccountRandomnessDeviceResponse,
        FeeAccountRandomnessDeviceResponse,
    };
    use ark_std::UniformRand;
    use polymesh_dart_bp::auth_proofs::keys::MasterSeed as BPMasterSeed;

    #[test]
    fn context_composition_preserves_operation_binding() {
        assert_eq!(compose_ctx(&[], b"operation"), b"operation");
        assert_eq!(
            compose_ctx(b"batch", b"operation"),
            (
                b"batch".as_slice(),
                CONTEXT_SEPARATOR_LABEL,
                b"operation".as_slice()
            )
                .encode()
        );
        assert_ne!(compose_ctx(b"a", b"bc"), compose_ctx(b"ab", b"c"));
        assert_ne!(
            compose_ctx(b"batch-a", b"operation"),
            compose_ctx(b"batch-b", b"operation")
        );
    }
    use crate::device::{
        DeviceGenerators, account_state_from_pubkeys, account_state_from_pubkeys_given_randomness,
        fee_account_state_from_pubkey_given_randomness,
    };
    use crate::key_distribution_proof::KeyDistributionProof;
    use crate::mint_split::MintHostProtocol;
    use crate::split_types::{AffirmationDeviceRequest, AffirmationDeviceResponse};
    use ark_ec::short_weierstrass::Affine;
    use bounded_collections::BoundedVec;
    use dock_crypto_utils::elgamal::Ciphertext;
    use polymesh_dart_common::NullifierSkGenCounter;
    use rand_core::SeedableRng;

    /// Measure the overhead of this wrapper for the settlement proof and the sender/receiver
    /// affirmation proofs. For each it measures the wrapper's public-API verify time and SCALE size,
    /// and — by reaching the `inner` core proof — the core dart-bp `verify`, compressed
    /// size, and the arkworks serialize/deserialize (`encode`/`decode`) that are the wrapper's prove-
    /// and verify-side overhead.
    /// Ignored by default because proving is slow; run with
    /// `cargo test --release --lib wrapper_overhead -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn wrapper_overhead() {
        use crate::curve_tree::*;
        use std::time::{Duration, Instant};

        fn bench<T>(iters: usize, mut f: impl FnMut() -> T) -> (Duration, T) {
            let mut ds = Vec::with_capacity(iters);
            let mut last = None;
            for _ in 0..iters {
                let t0 = Instant::now();
                let v = std::hint::black_box(f());
                ds.push(t0.elapsed());
                last = Some(v);
            }
            ds.sort();
            (ds[ds.len() / 2], last.unwrap())
        }
        fn ms(d: Duration) -> f64 {
            d.as_secs_f64() * 1000.0
        }

        let mut rng = rand_chacha::ChaCha20Rng::from_seed([9u8; 32]);
        let mut asset_tree = AssetCurveTree::new().unwrap();
        let mut account_tree =
            ProverCurveTree::<ACCOUNT_TREE_L, ACCOUNT_TREE_M, AccountTreeConfig>::new(
                ACCOUNT_TREE_HEIGHT,
            )
            .unwrap();
        let account_params = account_tree.params().clone();

        let issuer_keys = AccountKeys::rand(&mut rng).unwrap();
        let issuer_acct = issuer_keys.public_keys();
        let investor_keys = AccountKeys::rand(&mut rng).unwrap();
        let investor_acct = investor_keys.public_keys();
        let auditor = AccountKeys::rand(&mut rng).unwrap().public_keys();
        let ctx = b"wrapper_overhead";

        let asset_id: AssetId = 0;
        let asset_state =
            AssetState::new::<()>(asset_id, &[(auditor.acct, auditor.enc)], &[]).unwrap();
        let asset_lookup = AssetKeysLookup::from(&asset_state);
        asset_tree.set_asset_state(asset_state.clone()).unwrap();

        let (_p, mut issuer_state) = AccountAssetRegistrationProof::<()>::new(
            &mut rng,
            &issuer_keys,
            asset_id,
            0,
            ctx,
            &account_params,
            None,
        )
        .unwrap();
        issuer_state.commit_pending_state().unwrap();
        account_tree
            .insert(
                issuer_state
                    .current_commitment()
                    .unwrap()
                    .as_leaf_value()
                    .unwrap(),
            )
            .unwrap();

        let (_, mut investor_state) = AccountAssetRegistrationProof::<()>::new(
            &mut rng,
            &investor_keys,
            asset_id,
            0,
            ctx,
            &account_params,
            None,
        )
        .unwrap();
        investor_state.commit_pending_state().unwrap();
        account_tree
            .insert(
                investor_state
                    .current_commitment()
                    .unwrap()
                    .as_leaf_value()
                    .unwrap(),
            )
            .unwrap();

        let mint = AssetMintingProof::<(), _>::new(
            &mut rng,
            &issuer_keys,
            ctx,
            &mut issuer_state,
            &account_tree,
            1000,
        )
        .unwrap();
        issuer_state.commit_pending_state().unwrap();
        account_tree
            .insert(
                mint.updated_account_state_commitment
                    .as_leaf_value()
                    .unwrap(),
            )
            .unwrap();

        let asset_root = asset_tree.root().unwrap();
        let asset_root_node = asset_root.root_node().unwrap();
        let account_root = account_tree.root().unwrap();
        let account_root_node = account_root.root_node().unwrap();

        const K: usize = 11;

        let leg_builder = || LegBuilder {
            sender: issuer_acct,
            receiver: investor_acct,
            asset: asset_state.clone(),
            amount: 500,
            config: LegConfig::default(),
            public_enc_keys: vec![],
        };

        // Settlement.
        let settlement: SettlementProof = SettlementBuilder::new(b"wrapper_overhead")
            .leg(leg_builder())
            .encrypt_and_prove(&mut rng, &asset_tree.tree)
            .unwrap();
        let settle_size = settlement.encode().len();
        let leg = match &settlement.legs[0] {
            AnySettlementLegProof::HiddenAssetId(p) => p,
            AnySettlementLegProof::RevealedAssetId(_) => {
                unreachable!("default LegConfig hides the asset id")
            }
        };
        let settle_core = leg.inner.decode().unwrap();
        let settle_core_size = settle_core.compressed_size();
        let settle_ctx = settlement.leg_ctx(0);

        let (settle_prove, _) = bench(K, || {
            SettlementBuilder::<()>::new(b"wrapper_overhead")
                .leg(leg_builder())
                .encrypt_and_prove(&mut rng, &asset_tree.tree)
                .unwrap()
        });
        let (settle_verify, _) = bench(K, || {
            settlement
                .verify(&asset_root, &asset_lookup, &mut rng)
                .unwrap()
        });
        let (settle_core_verify, _) = bench(K, || {
            leg.verify_core(&settle_core, &settle_ctx, &asset_root_node, &mut rng)
                .unwrap()
        });
        let (settle_decode, _) = bench(K, || leg.inner.decode().unwrap());
        let (settle_encode, _) = bench(K, || {
            let mut buf = Vec::new();
            settle_core.serialize_compressed(&mut buf).unwrap();
            buf
        });

        // Affirmations share this leg's encryption and reference.
        let leg_enc = settlement.legs[0].leg_enc().clone();
        let leg_ref = LegRef::new(settlement.settlement_ref(), 0 as _);

        // Sender affirmation.
        let send_proof: SenderAffirmationProof = {
            let mut acct = issuer_state.clone();
            SenderAffirmationProof::new(
                &mut rng,
                &issuer_keys,
                &leg_ref,
                500,
                &leg_enc,
                &mut acct,
                &account_tree,
            )
            .unwrap()
        };
        let send_size = send_proof.encode().len();
        let send_core = send_proof.inner.decode().unwrap();
        let send_core_size = send_core.compressed_size();

        let (send_prove, _) = bench(K, || {
            let mut acct = issuer_state.clone();
            SenderAffirmationProof::<()>::new(
                &mut rng,
                &issuer_keys,
                &leg_ref,
                500,
                &leg_enc,
                &mut acct,
                &account_tree,
            )
            .unwrap()
        });
        let (send_verify, _) = bench(K, || {
            send_proof
                .verify(&leg_enc, &account_root, &mut rng)
                .unwrap()
        });
        let (send_core_verify, _) = bench(K, || {
            send_proof
                .verify_core(&send_core, &[], &leg_enc, &account_root_node, &mut rng)
                .unwrap()
        });
        let (send_decode, _) = bench(K, || send_proof.inner.decode().unwrap());
        let (send_encode, _) = bench(K, || {
            let mut buf = Vec::new();
            send_core.serialize_compressed(&mut buf).unwrap();
            buf
        });

        // Receiver affirmation (note: &leg_enc before amount).
        let recv_proof: ReceiverAffirmationProof = {
            let mut acct = investor_state.clone();
            ReceiverAffirmationProof::new(
                &mut rng,
                &investor_keys,
                &leg_ref,
                &leg_enc,
                500,
                &mut acct,
                &account_tree,
            )
            .unwrap()
        };
        let recv_size = recv_proof.encode().len();
        let recv_core = recv_proof.inner.decode().unwrap();
        let recv_core_size = recv_core.compressed_size();

        let (recv_prove, _) = bench(K, || {
            let mut acct = investor_state.clone();
            ReceiverAffirmationProof::<()>::new(
                &mut rng,
                &investor_keys,
                &leg_ref,
                &leg_enc,
                500,
                &mut acct,
                &account_tree,
            )
            .unwrap()
        });
        let (recv_verify, _) = bench(K, || {
            recv_proof
                .verify(&leg_enc, &account_root, &mut rng)
                .unwrap()
        });
        let (recv_core_verify, _) = bench(K, || {
            recv_proof
                .verify_core(&recv_core, &[], &leg_enc, &account_root_node, &mut rng)
                .unwrap()
        });
        let (recv_decode, _) = bench(K, || recv_proof.inner.decode().unwrap());
        let (recv_encode, _) = bench(K, || {
            let mut buf = Vec::new();
            recv_core.serialize_compressed(&mut buf).unwrap();
            buf
        });

        println!(
            "\nwrapper overhead (median K={K}, --release); times ms, sizes B (wrapper SCALE / core compressed)"
        );
        println!(
            "{:<26}{:>11}{:>11}{:>11}{:>10}{:>10}{:>9}{:>9}",
            "op", "prove", "verify", "core_vfy", "decode", "encode", "size", "core_sz"
        );
        let row = |name: &str,
                   prove: Duration,
                   verify: Duration,
                   core_verify: Duration,
                   decode: Duration,
                   encode: Duration,
                   size: usize,
                   core_size: usize| {
            println!(
                "{:<26}{:>11.3}{:>11.3}{:>11.3}{:>10.3}{:>10.3}{:>9}{:>9}",
                name,
                ms(prove),
                ms(verify),
                ms(core_verify),
                ms(decode),
                ms(encode),
                size,
                core_size
            );
        };
        row(
            "SettlementProof",
            settle_prove,
            settle_verify,
            settle_core_verify,
            settle_decode,
            settle_encode,
            settle_size,
            settle_core_size,
        );
        row(
            "SenderAffirmationProof",
            send_prove,
            send_verify,
            send_core_verify,
            send_decode,
            send_encode,
            send_size,
            send_core_size,
        );
        row(
            "ReceiverAffirmationProof",
            recv_prove,
            recv_verify,
            recv_core_verify,
            recv_decode,
            recv_encode,
            recv_size,
            recv_core_size,
        );
        println!(
            "\nverify overhead = wrapper verify - core verify (~ core decode); size overhead = SCALE - core compressed"
        );

        for (size, core_size) in [
            (settle_size, settle_core_size),
            (send_size, send_core_size),
            (recv_size, recv_core_size),
        ] {
            assert!(core_size > 0 && size >= core_size);
        }
        assert!(settle_verify >= settle_core_verify);
        assert!(send_verify >= send_core_verify);
        assert!(recv_verify >= recv_core_verify);
    }

    #[test]
    fn asset_frozen_state_commitment() {
        let mut state = AssetState::new::<()>(0, &[], &[]).unwrap();
        assert!(!state.frozen);
        let unfrozen_leaf = state.commitment().unwrap();
        assert_eq!(
            unfrozen_leaf,
            state.keys.commitment(state.asset_id).unwrap()
        );
        state.frozen = true;
        let asset_data = state.asset_data().unwrap();
        assert!(asset_data.frozen);
        let frozen_leaf = state.commitment().unwrap();
        assert_ne!(frozen_leaf, unfrozen_leaf);
        assert_eq!(
            frozen_leaf,
            CompressedLeafValue::<AssetTreeConfig>::from_affine(asset_data.commitment).unwrap()
        );
        let decoded = AssetState::decode(&mut &state.encode()[..]).unwrap();
        assert!(decoded.frozen);
        assert_eq!(decoded.commitment().unwrap(), frozen_leaf);
        let mut encoded_data = Vec::new();
        asset_data.serialize_compressed(&mut encoded_data).unwrap();
        let decoded_data = AssetCommitmentData::deserialize_compressed(&encoded_data[..]).unwrap();
        assert!(decoded_data.frozen);
        assert_eq!(decoded_data.commitment, asset_data.commitment);
        state.frozen = false;
        assert_eq!(state.commitment().unwrap(), unfrozen_leaf);
    }

    #[test]
    fn test_dart_bp_generators_encode_decode() {
        let gens = dart_gens().clone();

        let mut encoded = Vec::new();
        gens.serialize_uncompressed(&mut encoded).unwrap();
        let decoded: DartBPGenerators =
            CanonicalDeserialize::deserialize_uncompressed(&encoded[..]).unwrap();
        assert_eq!(gens, decoded);
    }

    #[test]
    fn test_deserialize_compressed_exact() {
        use encode::deserialize_compressed_exact;

        let point = dart_gens().sig_key_gen();
        let mut bytes = Vec::new();
        point.serialize_compressed(&mut bytes).unwrap();

        // Exact bytes deserialize successfully.
        let decoded: PallasA = deserialize_compressed_exact(&bytes).unwrap();
        assert_eq!(point, decoded);

        // Trailing bytes are rejected.
        let mut with_trailing = bytes.clone();
        with_trailing.push(0u8);
        assert!(deserialize_compressed_exact::<PallasA>(&with_trailing).is_err());

        // Truncated bytes are rejected.
        let truncated = &bytes[..bytes.len() - 1];
        assert!(deserialize_compressed_exact::<PallasA>(truncated).is_err());
    }

    #[test]
    fn test_compressed_affine_rejects_non_canonical_identity() {
        let canonical = CompressedAffine::zero::<ark_pallas::PallasConfig>();
        assert!(PallasA::try_from(&canonical).unwrap().is_zero());

        // Identity with the sign bit set is rejected by arkworks and by the wrapper.
        let mut signed = *canonical.as_bytes();
        signed[31] |= 0x80;
        assert!(PallasA::deserialize_compressed(&signed[..]).is_err());
        let signed = CompressedAffine::from_str(&hex::encode(signed)).unwrap();
        assert!(PallasA::try_from(&signed).is_err());

        // Non-identity points decode as before.
        let point = dart_gens().sig_key_gen();
        assert_eq!(
            PallasA::try_from(&CompressedAffine::from(&point)).unwrap(),
            point
        );
    }

    #[test]
    fn from_str_works() {
        let mut rng = rand::thread_rng();
        let pk = AccountKeys::rand(&mut rng).unwrap().public_keys().enc;
        let hex = pk.to_string();
        for s in [
            hex.clone(),
            format!("0x{hex}"),
            format!("0X{hex}"),
            format!("0X{}", hex.to_uppercase()),
        ] {
            assert_eq!(EncryptionPublicKey::from_str(&s).unwrap(), pk);
        }

        let settlement_ref: SettlementRef = format!("0X{}", "AB".repeat(32)).parse().unwrap();
        assert_eq!(settlement_ref.0, [0xab; 32]);
    }

    #[test]
    fn key_distribution() {
        let mut rng = rand::thread_rng();
        let distributor = EncryptionKeyPair::rand(&mut rng).unwrap();
        let recipient = AccountKeys::rand(&mut rng).unwrap();
        let params = curve_tree::get_account_curve_tree_parameters();
        let nonce = b"test-nonce";

        let proof = KeyDistributionProof::<()>::new(
            &mut rng,
            &distributor,
            vec![recipient.enc.public.clone()],
            nonce,
            params,
        )
        .unwrap();
        proof.verify(nonce, params, &mut rng).unwrap();

        let recovered = proof.decrypt(0, &recipient.enc.secret).unwrap();
        assert_eq!(recovered, distributor.secret.inner().0);

        let pair = proof.decrypt_for_recipient(&recipient.enc).unwrap();
        assert_eq!(pair.public, distributor.public);
        assert_eq!(pair.secret.inner().0, distributor.secret.inner().0);

        let outsider = EncryptionKeyPair::rand(&mut rng).unwrap();
        assert!(matches!(
            proof.decrypt_for_recipient(&outsider),
            Err(Error::NotAParty)
        ));

        let mut wrong_public_key = proof.clone();
        wrong_public_key.public_key = outsider.public;
        assert!(matches!(
            wrong_public_key.decrypt_for_recipient(&recipient.enc),
            Err(Error::InconsistentKeyPair {
                key: KeyPairKind::Encryption,
                reason: KeyPairInconsistency::Mismatch
            })
        ));
    }

    fn check_key_distribution_recipient_limit<T: DartLimits>() {
        let mut rng = rand::thread_rng();
        let distributor = EncryptionKeyPair::rand(&mut rng).unwrap();
        let max_recipients = T::MaxKeyDistributionRecipients::get() as usize;
        let recipients = (0..max_recipients + 1)
            .map(|_| EncryptionKeyPair::rand(&mut rng).unwrap())
            .collect::<Vec<_>>();
        let params = curve_tree::get_account_curve_tree_parameters();
        let nonce = b"test-nonce";

        let proof = KeyDistributionProof::<T>::new(
            &mut rng,
            &distributor,
            recipients[..max_recipients]
                .iter()
                .map(|r| r.public.clone())
                .collect(),
            nonce,
            params,
        )
        .unwrap();
        assert_eq!(proof.recipient_pks.len(), max_recipients);

        let decoded = KeyDistributionProof::<T>::decode(&mut &proof.encode()[..]).unwrap();
        decoded.verify(nonce, params, &mut rng).unwrap();
        let index = decoded
            .recipient_pks
            .iter()
            .position(|pk| *pk == recipients[0].public)
            .unwrap();
        let recovered = decoded.decrypt(index, &recipients[0].secret).unwrap();
        assert_eq!(recovered, distributor.secret.inner().0);

        for recipient in &recipients[..max_recipients] {
            let pair = decoded.decrypt_for_recipient(recipient).unwrap();
            assert_eq!(pair.public, distributor.public);
            assert_eq!(pair.secret.inner().0, distributor.secret.inner().0);
        }
        assert!(matches!(
            decoded.decrypt_for_recipient(&recipients[max_recipients]),
            Err(Error::NotAParty)
        ));

        assert!(matches!(
            KeyDistributionProof::<T>::new(
                &mut rng,
                &distributor,
                recipients.iter().map(|r| r.public.clone()).collect(),
                nonce,
                params,
            ),
            Err(Error::TooManyPublicInputsInProof)
        ));
    }

    #[test]
    fn key_distribution_recipient_limit() {
        check_key_distribution_recipient_limit::<()>();
        check_key_distribution_recipient_limit::<PolymeshLimits>();
    }

    #[test]
    fn test_fee_reg_split() {
        let mut rng = rand::thread_rng();
        let ctx = b"test-fee-reg-split";

        let keys = AccountKeys::rand(&mut rng).unwrap();
        let asset_id: AssetId = 0;
        let balance: Balance = 1000;

        let counter = 0;

        let (account_state, rho_randomness) =
            FeeAccountAssetState::new(&mut rng, &keys.acct.public, asset_id, balance, counter)
                .unwrap();

        let (protocol, device_request) = FeeRegHostProtocol::init(
            &mut rng,
            &keys.acct.public,
            &account_state,
            rho_randomness,
            counter,
            ctx,
        )
        .unwrap();

        let device_response = create_fee_account_registration_auth_proof_given_randomness(
            &mut rng,
            &(&keys.acct).into(),
            account_state
                .current_state
                .initial_randomness
                .decode()
                .unwrap(),
            rho_randomness,
            &device_request,
            &crate::device::DeviceGenerators::from_host(),
        )
        .unwrap();

        let proof = protocol
            .finish::<_, ()>(&mut rng, &device_response)
            .unwrap();

        proof.verify(ctx, &mut rng).unwrap();
    }

    #[test]
    fn test_fee_topup_split() {
        let mut rng = rand::thread_rng();
        let ctx = b"test-fee-topup-split";

        let keys = AccountKeys::rand(&mut rng).unwrap();
        let asset_id: AssetId = 0;
        let initial_balance: Balance = 1000;
        let topup_amount: Balance = 500;

        let mut account_state =
            FeeAccountAssetState::new(&mut rng, &keys.acct.public, asset_id, initial_balance, 0)
                .unwrap()
                .0;

        let mut fee_tree =
            ProverCurveTree::<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, FeeAccountTreeConfig>::new(
                FEE_ACCOUNT_TREE_HEIGHT,
            )
            .unwrap();
        let leaf = account_state
            .current_commitment()
            .unwrap()
            .as_leaf_value()
            .unwrap();
        fee_tree.insert(leaf).unwrap();
        fee_tree.store_root().unwrap();

        let (protocol, device_request) = FeeTopupHostProtocol::<FeeAccountTreeConfig>::init(
            &mut rng,
            &keys.acct.public,
            &mut account_state,
            topup_amount,
            ctx,
            &fee_tree,
        )
        .unwrap();

        let device_response = create_fee_account_auth_proof(
            &mut rng,
            &(&keys.acct).into(),
            &device_request,
            &crate::device::DeviceGenerators::from_host(),
        )
        .unwrap();

        let tree_params = FeeAccountTreeConfig::parameters();
        let proof = protocol
            .finish::<_, ()>(&mut rng, &device_response, tree_params)
            .unwrap();

        let root = fee_tree.root().unwrap().root_node().unwrap();
        proof.verify(&mut rng, ctx, &root).unwrap();
    }

    #[test]
    fn test_fee_topup_batched_verify() {
        let mut rng = rand::rngs::StdRng::seed_from_u64(0);
        let ctx = b"test-fee-topup-batched";
        let asset_id: AssetId = 0;
        let initial_balance: Balance = 1000;
        let topup_amount: Balance = 500;

        let mut fee_tree =
            ProverCurveTree::<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, FeeAccountTreeConfig>::new(
                FEE_ACCOUNT_TREE_HEIGHT,
            )
            .unwrap();

        // Build several fee accounts, inserting each pre-topup state into the tree.
        let keys: Vec<_> = (0..3)
            .map(|_| AccountKeys::rand(&mut rng).unwrap())
            .collect();
        let mut states = Vec::new();
        for k in &keys {
            let state =
                FeeAccountAssetState::new(&mut rng, &k.acct.public, asset_id, initial_balance, 0)
                    .unwrap()
                    .0;
            let leaf = state.current_commitment().unwrap().as_leaf_value().unwrap();
            fee_tree.insert(leaf).unwrap();
            states.push(state);
        }
        fee_tree.store_root().unwrap();

        let mut topups: Vec<(&AccountKeyPair, Balance, FeeAccountAssetState)> = keys
            .iter()
            .zip(states)
            .map(|(k, state)| (&k.acct, topup_amount, state))
            .collect();

        let batched =
            BatchedFeeAccountTopupProof::<()>::new(&mut rng, &mut topups, ctx, &fee_tree).unwrap();
        assert_eq!(batched.len(), keys.len());

        let root = fee_tree.root().unwrap();
        batched.batched_verify(&mut rng, ctx, &root).unwrap();
    }

    #[test]
    fn test_fee_reg_batched_verify_rejects_bad_proof() {
        // A batch with one proof whose public inputs are altered is rejected.
        let mut rng = rand::rngs::StdRng::seed_from_u64(0);
        let ctx = b"test-fee-reg-batched";
        let asset_id: AssetId = 0;
        let balance: Balance = 1000;

        // Built on this thread since their lazy initialization inside the batch's `par_iter` can deadlock.
        FeeAccountTreeConfig::parameters();

        let keys: Vec<_> = (0..3)
            .map(|_| AccountKeys::rand(&mut rng).unwrap())
            .collect();
        let registrations: Vec<_> = keys
            .iter()
            .map(|k| (&k.acct, asset_id, balance, 0))
            .collect();
        let (batched, _) =
            BatchedFeeAccountRegistrationProof::<()>::new(&mut rng, &registrations, ctx).unwrap();
        batched.verify(ctx, &mut rng).unwrap();
        assert!(batched.verify(b"wrong-ctx", &mut rng).is_err());

        let tamper = |f: &dyn Fn(&mut FeeAccountRegistrationProof)| {
            let mut proofs = batched.proofs.clone().into_inner();
            f(&mut proofs[1]);
            BatchedFeeAccountRegistrationProof::<()> {
                proofs: proofs.try_into().unwrap(),
            }
        };
        assert!(tamper(&|p| p.amount += 1).verify(ctx, &mut rng).is_err());
        assert!(tamper(&|p| p.counter += 1).verify(ctx, &mut rng).is_err());
        assert!(tamper(&|p| p.asset_id += 1).verify(ctx, &mut rng).is_err());
        let other_inner = batched.proofs[0].inner.clone();
        assert!(
            tamper(&|p| p.inner = other_inner.clone())
                .verify(ctx, &mut rng)
                .is_err()
        );
    }

    #[test]
    fn test_fee_payment_split() {
        let mut rng = rand::thread_rng();
        let ctx = b"test-fee-payment-split";

        let keys = AccountKeys::rand(&mut rng).unwrap();
        let asset_id: AssetId = 0;
        let initial_balance: Balance = 1000;
        let topup_amount: Balance = 500;
        let payment_amount: Balance = 100;

        let mut fee_state =
            FeeAccountAssetState::new(&mut rng, &keys.acct.public, asset_id, initial_balance, 0)
                .unwrap()
                .0;

        let mut fee_tree =
            ProverCurveTree::<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, FeeAccountTreeConfig>::new(
                FEE_ACCOUNT_TREE_HEIGHT,
            )
            .unwrap();
        let leaf = fee_state
            .current_commitment()
            .unwrap()
            .as_leaf_value()
            .unwrap();
        fee_tree.insert(leaf).unwrap();
        fee_tree.store_root().unwrap();

        let topup_proof = FeeAccountTopupProof::<()>::new(
            &mut rng,
            &keys.acct,
            &mut fee_state,
            topup_amount,
            ctx,
            &fee_tree,
        )
        .unwrap();
        fee_state.commit_pending_state().unwrap();

        let leaf = topup_proof
            .updated_account_state_commitment
            .as_leaf_value()
            .unwrap();
        fee_tree.insert(leaf).unwrap();
        fee_tree.store_root().unwrap();

        let (protocol, device_request) = FeePaymentHostProtocol::<FeeAccountTreeConfig>::init(
            &mut rng,
            &mut fee_state,
            payment_amount,
            ctx,
            &fee_tree,
        )
        .unwrap();

        let gens = crate::device::DeviceGenerators::from_host_given_pc_gens(
            FeeAccountTreeConfig::parameters()
                .even_parameters
                .sl_params
                .pc_gens(),
        );
        let device_response =
            create_fee_payment_auth_proof(&mut rng, &(&keys.acct).into(), &device_request, &gens)
                .unwrap();

        let root = fee_tree.root().unwrap();
        let root_block = fee_tree.get_block_number().unwrap();
        let tree_params = FeeAccountTreeConfig::parameters();
        let proof = protocol
            .finish::<_, ()>(&mut rng, &device_response, root_block, tree_params)
            .unwrap();

        proof.verify(&mut rng, ctx, root).unwrap();
    }

    #[test]
    fn test_account_reg_split() {
        let mut rng = rand::thread_rng();
        let ctx = b"test-account-reg-split";
        let asset_id: AssetId = 1;
        let counter: NullifierSkGenCounter = 0;

        let tree_params = AccountTreeConfig::parameters();

        let keys = AccountKeys::rand(&mut rng).unwrap();

        let (account_state, rho_randomness) =
            keys.init_asset_state(asset_id, counter, ctx).unwrap();

        let (protocol, device_request) = AccountRegHostProtocol::init(
            &mut rng,
            &account_state,
            rho_randomness,
            counter,
            ctx,
            None,
        )
        .unwrap();

        let gens = crate::device::DeviceGenerators::from_host();
        let device_response = create_registration_auth_proof_given_randomness(
            &mut rng,
            &(&keys).into(),
            account_state.bp_current_state().unwrap().0.randomness(),
            rho_randomness,
            &device_request,
            &gens,
        )
        .unwrap();

        let proof: AccountAssetRegistrationProof<()> = protocol
            .finish(&mut rng, &device_response, tree_params)
            .unwrap();

        proof
            .verify(ctx, tree_params, &mut rng, &AssetPkTLookup::default())
            .unwrap();
    }

    #[test]
    fn account_reg_split_binds_device_account() {
        // A split registration proof verifies only for the account the device computes from its seed,
        // not for a commitment the host registers with other randomness.

        let mut rng = rand::thread_rng();
        let ctx = b"test-account-reg-split";
        let asset_id: AssetId = 1;
        let counter: NullifierSkGenCounter = 0;
        let tree_params = AccountTreeConfig::parameters();
        let seed = BPMasterSeed::new(b"account-reg-split-seed".repeat(2));
        let keys = AuthSigningKeys::from_master_seed(&seed, b"", 0).unwrap();
        let pk_aff = (dart_gens().sig_key_gen() * keys.sk_aff).into_affine();
        let pk_enc = (dart_gens().enc_key_gen() * keys.sk_enc).into_affine();
        let device_randomness = derive_account_randomness(
            &seed,
            b"",
            0,
            &AccountRandomnessDeviceRequest { asset_id, counter },
        )
        .unwrap();

        let prove_and_verify = |account_state: &AccountAssetState, rho_randomness| {
            let mut rng = rand::thread_rng();
            let (protocol, device_request) = AccountRegHostProtocol::init(
                &mut rng,
                account_state,
                rho_randomness,
                counter,
                ctx,
                None,
            )
            .unwrap();
            let device_response = create_registration_auth_proof(
                &mut rng,
                &keys,
                &seed,
                b"",
                0,
                &device_request,
                &DeviceGenerators::from_host(),
            )
            .unwrap();
            let proof: AccountAssetRegistrationProof<()> = protocol
                .finish(&mut rng, &device_response, tree_params)
                .unwrap();
            proof.verify(ctx, tree_params, &mut rng, &AssetPkTLookup::default())
        };

        let (seed_state, seed_rho_randomness) = account_state_from_pubkeys_given_randomness(
            pk_aff,
            pk_enc,
            asset_id,
            counter,
            ctx,
            &device_randomness,
        )
        .unwrap();
        prove_and_verify(&seed_state, seed_rho_randomness).unwrap();

        // Host-chosen randomness.
        let (host_state, host_rho_randomness) =
            account_state_from_pubkeys(&mut rng, pk_aff, pk_enc, asset_id, counter, ctx).unwrap();
        assert!(prove_and_verify(&host_state, host_rho_randomness).is_err());

        // Seed randomness with a host-chosen `rho_randomness`.
        let host_rho = AccountRandomnessDeviceResponse {
            randomness: device_randomness.randomness.clone(),
            rho_randomness: WrappedCanonical::wrap(&PallasScalar::rand(&mut rng)).unwrap(),
        };
        let (host_rho_state, host_rho_randomness) = account_state_from_pubkeys_given_randomness(
            pk_aff, pk_enc, asset_id, counter, ctx, &host_rho,
        )
        .unwrap();
        assert!(prove_and_verify(&host_rho_state, host_rho_randomness).is_err());
    }

    #[test]
    fn fee_reg_split_binds_device_account() {
        // A split fee registration proof verifies only for the fee account the device computes from
        // its seed, not for a commitment the host registers with other randomness.

        let ctx = b"test-fee-account-reg-split";
        let asset_id: AssetId = 0;
        let balance: Balance = 1000;
        let counter: NullifierSkGenCounter = 0;
        let seed = BPMasterSeed::new(b"fee-reg-split-seed".repeat(2));
        let key = AuthSigningKey {
            sk: AuthSigningKeys::from_master_seed(&seed, b"", 0)
                .unwrap()
                .sk_aff,
        };
        let pk = AccountPublicKey::from_affine((dart_gens().sig_key_gen() * key.sk).into_affine())
            .unwrap();
        let device_randomness = derive_fee_account_randomness(
            &seed,
            b"",
            0,
            &AccountRandomnessDeviceRequest { asset_id, counter },
        )
        .unwrap();

        let prove_and_verify = |randomness: &FeeAccountRandomnessDeviceResponse| {
            let mut rng = rand::thread_rng();
            let (account_state, rho_randomness) = fee_account_state_from_pubkey_given_randomness(
                &pk, asset_id, balance, counter, randomness,
            )
            .unwrap();
            let (protocol, device_request) = FeeRegHostProtocol::init(
                &mut rng,
                &pk,
                &account_state,
                rho_randomness,
                counter,
                ctx,
            )
            .unwrap();
            let device_response = create_fee_account_registration_auth_proof(
                &mut rng,
                &key,
                &seed,
                b"",
                0,
                &device_request,
                &DeviceGenerators::from_host(),
            )
            .unwrap();
            protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap()
                .verify(ctx, &mut rng)
        };

        prove_and_verify(&device_randomness).unwrap();

        // Host-chosen randomness, or one of the seed's two values replaced.
        let host_value = || WrappedCanonical::wrap(&PallasScalar::rand(&mut rand::thread_rng()));
        for randomness in [
            FeeAccountRandomnessDeviceResponse {
                randomness: host_value().unwrap(),
                rho_randomness: host_value().unwrap(),
            },
            FeeAccountRandomnessDeviceResponse {
                randomness: device_randomness.randomness.clone(),
                rho_randomness: host_value().unwrap(),
            },
            FeeAccountRandomnessDeviceResponse {
                randomness: host_value().unwrap(),
                rho_randomness: device_randomness.rho_randomness.clone(),
            },
        ] {
            assert!(prove_and_verify(&randomness).is_err());
        }
    }

    #[test]
    fn test_batched_account_reg_split() {
        let mut rng = rand::rngs::StdRng::from_entropy();
        let ctx = b"test-batched-account-reg-split";
        let asset_id: AssetId = 1;
        let counter: NullifierSkGenCounter = 0;

        let tree_params = AccountTreeConfig::parameters();

        let keys1 = AccountKeys::rand(&mut rng).unwrap();
        let keys2 = AccountKeys::rand(&mut rng).unwrap();

        let (account_state1, rho_randomness1) =
            keys1.init_asset_state(asset_id, counter, ctx).unwrap();
        let (account_state2, rho_randomness2) =
            keys2.init_asset_state(asset_id, counter, ctx).unwrap();

        let (protocol1, device_request1) = AccountRegHostProtocol::init(
            &mut rng,
            &account_state1,
            rho_randomness1,
            counter,
            ctx,
            None,
        )
        .unwrap();
        let (protocol2, device_request2) = AccountRegHostProtocol::init(
            &mut rng,
            &account_state2,
            rho_randomness2,
            counter,
            ctx,
            None,
        )
        .unwrap();

        let gens = crate::device::DeviceGenerators::from_host();
        let device_response1 = create_registration_auth_proof_given_randomness(
            &mut rng,
            &(&keys1).into(),
            account_state1.bp_current_state().unwrap().0.randomness(),
            rho_randomness1,
            &device_request1,
            &gens,
        )
        .unwrap();
        let device_response2 = create_registration_auth_proof_given_randomness(
            &mut rng,
            &(&keys2).into(),
            account_state2.bp_current_state().unwrap().0.randomness(),
            rho_randomness2,
            &device_request2,
            &gens,
        )
        .unwrap();

        let proof1 = protocol1
            .finish(&mut rng, &device_response1, tree_params)
            .unwrap();
        let proof2 = protocol2
            .finish(&mut rng, &device_response2, tree_params)
            .unwrap();

        let batched: BatchedAccountAssetRegistrationProof = BatchedAccountAssetRegistrationProof {
            proofs: {
                let mut proofs = BoundedVec::new();
                proofs.try_push(proof1).unwrap();
                proofs.try_push(proof2).unwrap();
                proofs
            },
        };

        batched
            .verify(ctx, tree_params, &mut rng, &AssetPkTLookup::default())
            .unwrap();
    }

    #[test]
    fn test_account_reg_with_pk_t() {
        let mut rng = rand::thread_rng();
        let ctx = b"test-account-reg-with-pk-t";
        let asset_id: AssetId = 1;
        let counter: NullifierSkGenCounter = 0;

        let tree_params = AccountTreeConfig::parameters();
        let keys = AccountKeys::rand(&mut rng).unwrap();

        let force_transfer_keys = EncryptionKeyPair::rand(&mut rng).unwrap();
        let wrong_keys = EncryptionKeyPair::rand(&mut rng).unwrap();

        let (proof, account_state) = AccountAssetRegistrationProof::<()>::new(
            &mut rng,
            &keys,
            asset_id,
            counter,
            ctx,
            tree_params,
            Some(force_transfer_keys.public),
        )
        .unwrap();

        // Verifying with the same pk_T succeeds.
        let mut asset_lookup = AssetPkTLookup::default();
        asset_lookup.add(asset_id, force_transfer_keys.public);

        let escrow = proof
            .verify(ctx, tree_params, &mut rng, &asset_lookup)
            .unwrap()
            .expect("verify returns the escrow of an asset with pk_T");

        // Verifying with no pk_T, or a different pk_T, must fail.
        assert!(
            proof
                .verify(ctx, tree_params, &mut rng, &AssetPkTLookup::default())
                .is_err()
        );
        let mut wrong_asset_lookup = AssetPkTLookup::default();
        wrong_asset_lookup.add(asset_id, wrong_keys.public);
        assert!(
            proof
                .verify(ctx, tree_params, &mut rng, &wrong_asset_lookup)
                .is_err()
        );

        // The escrow returned by verify must recover the account's actual registration state.
        assert!(proof.has_encrypted_state().unwrap());
        let recovered = escrow
            .recover_registration_state(
                &force_transfer_keys.secret,
                &proof.account,
                asset_id,
                ctx,
                &proof.account_state_commitment,
            )
            .unwrap();
        assert_eq!(recovered.current_state, account_state.current_state);
    }

    fn escrowed_registration(
        rng: &mut rand::rngs::ThreadRng,
    ) -> (
        AccountAssetRegistrationProof<()>,
        AccountAssetState,
        EncryptionKeyPair,
        Vec<u8>,
    ) {
        let ctx = b"trustee-recovery";
        let tree_params = AccountTreeConfig::parameters();
        let keys = AccountKeys::rand(rng).unwrap();
        let trustee = EncryptionKeyPair::rand(rng).unwrap();
        let (proof, account_state) = AccountAssetRegistrationProof::<()>::new(
            rng,
            &keys,
            1,
            0,
            ctx,
            tree_params,
            Some(trustee.public),
        )
        .unwrap();
        (proof, account_state, trustee, ctx.to_vec())
    }

    #[test]
    fn trustee_recovers_the_registration_state() {
        let mut rng = rand::thread_rng();
        let (proof, owner_state, trustee, ctx) = escrowed_registration(&mut rng);

        let recovered = proof
            .recover_registration_state(&trustee.secret, &ctx)
            .unwrap();
        assert_eq!(recovered.current_state, owner_state.current_state);
        assert_eq!(
            recovered.current_commitment().unwrap(),
            proof.account_state_commitment
        );
    }

    #[test]
    fn trustee_recovery_rejects_another_trustee_key() {
        let mut rng = rand::thread_rng();
        let (proof, _owner_state, _trustee, ctx) = escrowed_registration(&mut rng);
        let other = EncryptionKeyPair::rand(&mut rng).unwrap();

        let err = proof
            .recover_registration_state(&other.secret, &ctx)
            .unwrap_err();
        assert!(
            matches!(err, Error::EscrowChunkNotInRange(_)),
            "got {err:?}"
        );
    }

    #[test]
    fn trustee_recovery_rejects_another_identity() {
        let mut rng = rand::thread_rng();
        let (proof, _owner_state, trustee, _ctx) = escrowed_registration(&mut rng);

        let err = proof
            .recover_registration_state(&trustee.secret, b"another-identity")
            .unwrap_err();
        assert!(
            matches!(err, Error::EscrowCommitmentMismatch),
            "got {err:?}"
        );
    }

    #[test]
    fn trustee_recovery_needs_an_escrow() {
        let mut rng = rand::thread_rng();
        let ctx = b"trustee-recovery-needs-escrow";
        let tree_params = AccountTreeConfig::parameters();
        let keys = AccountKeys::rand(&mut rng).unwrap();
        let trustee = EncryptionKeyPair::rand(&mut rng).unwrap();
        let (proof, _account_state) =
            AccountAssetRegistrationProof::<()>::new(&mut rng, &keys, 1, 0, ctx, tree_params, None)
                .unwrap();

        let err = proof
            .recover_registration_state(&trustee.secret, ctx)
            .unwrap_err();
        assert!(matches!(err, Error::NoTrusteeEscrow), "got {err:?}");
    }

    #[test]
    fn escrow_recovery() {
        // The escrow taken from a registration proof survives a SCALE round trip as bytes and recovers the owner's
        // registration state, the same one the proof recovers; recovery rejects another account key and another asset.
        let mut rng = rand::thread_rng();
        let (proof, owner_state, trustee, ctx) = escrowed_registration(&mut rng);

        let bytes = proof.get_encrypted_state().unwrap().unwrap();
        let decoded =
            <EncryptedAccountStateBytes as Decode>::decode(&mut bytes.encode().as_slice()).unwrap();
        assert_eq!(decoded, bytes);
        let escrow = decoded.decode().unwrap();
        let recover = |account: &AccountPublicKeys, asset_id: AssetId| {
            escrow.recover_registration_state(
                &trustee.secret,
                account,
                asset_id,
                &ctx,
                &proof.account_state_commitment,
            )
        };

        let recovered = recover(&proof.account, proof.asset_id).unwrap();
        assert_eq!(recovered.current_state, owner_state.current_state);
        assert_eq!(
            recovered.current_state,
            proof
                .recover_registration_state(&trustee.secret, &ctx)
                .unwrap()
                .current_state
        );

        let mut another_account = proof.account.clone();
        another_account.enc = AccountKeys::rand(&mut rng).unwrap().public_keys().enc;
        let err = recover(&another_account, proof.asset_id).unwrap_err();
        assert!(
            matches!(err, Error::EscrowCommitmentMismatch),
            "got {err:?}"
        );

        let err = recover(&proof.account, proof.asset_id + 1).unwrap_err();
        assert!(
            matches!(err, Error::EscrowCommitmentMismatch),
            "got {err:?}"
        );
    }

    #[test]
    fn escrow_recovery_rejects_a_chunk_out_of_range() {
        let mut rng = rand::thread_rng();
        let (proof, _owner_state, trustee, ctx) = escrowed_registration(&mut rng);
        let enc_gen = dart_gens().force_transfer_enc_gen();
        let enc_key_gen = AccountCommitmentKeyTrait::sk_enc_gen(&dart_gens().account_comm_key());
        let mut escrow = proof
            .get_encrypted_state()
            .unwrap()
            .expect("escrowed registration")
            .decode()
            .unwrap();
        // Replace rho chunk 3 with an encryption of 2^ACCOUNT_CHUNK_BITS, out of range.
        let out_of_range =
            (enc_gen.into_group() * PallasScalar::from(1_u64 << ACCOUNT_CHUNK_BITS)).into_affine();
        escrow.rho.ciphertexts[3] = Ciphertext::new_given_randomness(
            &out_of_range,
            &PallasScalar::rand(&mut rng),
            &trustee.public.get_affine().unwrap(),
            &enc_key_gen,
        );

        let err = escrow
            .recover_registration_state(
                &trustee.secret,
                &proof.account,
                proof.asset_id,
                &ctx,
                &proof.account_state_commitment,
            )
            .unwrap_err();
        assert!(
            matches!(err, Error::EscrowChunkNotInRange(3)),
            "got {err:?}"
        );
    }

    #[test]
    fn test_account_reg_without_pk_t_has_no_encrypted_state() {
        let mut rng = rand::thread_rng();
        let ctx = b"test-account-reg-without-pk-t";
        let asset_id: AssetId = 1;
        let counter: NullifierSkGenCounter = 0;

        let tree_params = AccountTreeConfig::parameters();
        let keys = AccountKeys::rand(&mut rng).unwrap();

        let (proof, _account_state) = AccountAssetRegistrationProof::<()>::new(
            &mut rng,
            &keys,
            asset_id,
            counter,
            ctx,
            tree_params,
            None,
        )
        .unwrap();

        let escrow = proof
            .verify(ctx, tree_params, &mut rng, &AssetPkTLookup::default())
            .unwrap();
        assert!(escrow.is_none());
        assert!(!proof.has_encrypted_state().unwrap());
        assert!(proof.get_encrypted_state().unwrap().is_none());
    }

    #[test]
    fn account_registration_device_split() {
        // The device (holding secret keys) produces the sigma proof via the light
        // `create_key_registration_proof`; the host (no secret key) assembles the wire proof, which
        // then passes the exact `verify` that servers rely on. Also checks the assembled proof
        // carries the same public keys as the all-in-one `new`.
        let mut rng = rand::thread_rng();
        let identity = b"test-registration-device-split";

        let keys1 = AccountKeys::rand(&mut rng).unwrap();
        let keys2 = AccountKeys::rand(&mut rng).unwrap();

        // Light key material the device would derive from its seed.
        let device_keys = [
            (
                (
                    keys1.acct.secret.0.clone(),
                    keys1.acct.public.get_bp_key().unwrap(),
                ),
                (
                    keys1.enc.secret.0.clone(),
                    keys1.enc.public.get_bp_key().unwrap(),
                ),
            ),
            (
                (
                    keys2.acct.secret.0.clone(),
                    keys2.acct.public.get_bp_key().unwrap(),
                ),
                (
                    keys2.enc.secret.0.clone(),
                    keys2.enc.public.get_bp_key().unwrap(),
                ),
            ),
        ];

        let gens = dart_gens();
        let response = crate::bp::key_reg_split::create_key_registration_proof(
            &mut rng,
            &device_keys,
            identity,
            gens.sig_key_gen(),
            gens.enc_key_gen(),
        )
        .unwrap();

        let proof: AccountRegistrationProof = AccountRegistrationProof::assemble(response).unwrap();
        proof.verify(identity).unwrap();

        let direct =
            AccountRegistrationProof::<()>::new(&mut rng, &[keys1, keys2], identity).unwrap();
        assert_eq!(proof.accounts, direct.accounts);
        assert_eq!(proof.len(), 2);
    }

    #[test]
    fn encryption_key_registration_device_split() {
        // Same as above for the auditor/mediator encryption-key registration proof.
        let mut rng = rand::thread_rng();
        let identity = b"test-enc-key-registration-device-split";

        let k1 = EncryptionKeyPair::rand(&mut rng).unwrap();
        let k2 = EncryptionKeyPair::rand(&mut rng).unwrap();

        let device_keys = [
            (k1.secret.0.clone(), k1.public.get_bp_key().unwrap()),
            (k2.secret.0.clone(), k2.public.get_bp_key().unwrap()),
        ];

        let gens = dart_gens();
        let response = crate::bp::key_reg_split::create_encryption_key_registration_proof(
            &mut rng,
            &device_keys,
            identity,
            gens.enc_key_gen(),
        )
        .unwrap();

        let proof: EncryptionKeyRegistrationProof =
            EncryptionKeyRegistrationProof::assemble(response).unwrap();
        proof.verify(identity).unwrap();

        let direct =
            EncryptionKeyRegistrationProof::<()>::new(&mut rng, &[k1, k2], identity).unwrap();
        assert_eq!(proof.keys, direct.keys);
        assert_eq!(proof.len(), 2);
    }

    #[test]
    fn test_mint_split() {
        let mut rng = rand::thread_rng();
        let ctx = b"test-mint-split";
        let asset_id: AssetId = 1;
        let counter: NullifierSkGenCounter = 0;
        let mint_amount: Balance = 500;

        let keys = AccountKeys::rand(&mut rng).unwrap();
        let pk = keys.public_keys();

        let (mut account_state, _) = keys.init_asset_state(asset_id, counter, ctx).unwrap();

        let mut account_tree =
            ProverCurveTree::<ACCOUNT_TREE_L, ACCOUNT_TREE_M, AccountTreeConfig>::new(
                ACCOUNT_TREE_HEIGHT,
            )
            .unwrap();
        let leaf = account_state
            .current_commitment()
            .unwrap()
            .as_leaf_value()
            .unwrap();
        account_tree.insert(leaf).unwrap();
        account_tree.store_root().unwrap();

        let (protocol, device_request) = MintHostProtocol::<AccountTreeConfig>::init(
            &mut rng,
            &pk,
            &mut account_state,
            mint_amount,
            ctx,
            &account_tree,
        )
        .unwrap();

        let gens = crate::device::DeviceGenerators::from_host();
        let device_response =
            create_mint_auth_proof(&mut rng, &(&keys).into(), &device_request, &gens).unwrap();

        let root = account_tree.root().unwrap();
        let root_block = account_tree.get_block_number().unwrap();
        let tree_params = AccountTreeConfig::parameters();
        let proof: AssetMintingProof<()> = protocol
            .finish(&mut rng, &device_response, root_block, tree_params)
            .unwrap();

        proof.verify(ctx, root, &mut rng).unwrap();
    }

    fn make_affirmation_device_response<R: rand_core::RngCore + rand_core::CryptoRng>(
        rng: &mut R,
        keys: &AccountKeys,
        request: &AffirmationDeviceRequest,
        comm_re_rand_gen: Affine<PallasParameters>,
        anchor_gen: Affine<PallasParameters>,
    ) -> AffirmationDeviceResponse {
        let gens = dart_gens();
        let device_gens = crate::device::DeviceGenerators {
            account_comm_key: gens.account_comm_key().as_gens(),
            comm_re_rand_gen,
            anchor_gen,
            leg_asset_value_gen: gens.leg_asset_value_gen(),
        };
        create_affirmation_auth_proof(rng, &keys.into(), request, &device_gens).unwrap()
    }

    fn make_leg_and_tree_with_config<R: rand_core::RngCore + rand_core::CryptoRng>(
        rng: &mut R,
        sender_enc: EncryptionPublicKey,
        receiver_enc: EncryptionPublicKey,
        asset_id: AssetId,
        amount: Balance,
        reveal_asset_id: bool,
        state_leaf: AccountStateCommitment,
    ) -> (
        LegEncrypted,
        LegRef,
        ProverCurveTree<ACCOUNT_TREE_L, ACCOUNT_TREE_M, AccountTreeConfig>,
    ) {
        let leg = Leg::new(sender_enc, receiver_enc, asset_id, amount).unwrap();
        let mut leg_config = LegConfig::default();
        leg_config.reveal_asset_id = reveal_asset_id;
        let (_, leg_enc, _) = leg
            .encrypt(rng, leg_config.into(), vec![], vec![], vec![])
            .unwrap();
        let leg_ref = LegRef::new(SettlementRef([1; 32]), 0);
        let mut tree = ProverCurveTree::<ACCOUNT_TREE_L, ACCOUNT_TREE_M, AccountTreeConfig>::new(
            ACCOUNT_TREE_HEIGHT,
        )
        .unwrap();
        let leaf = state_leaf.as_leaf_value().unwrap();
        tree.insert(leaf).unwrap();
        tree.store_root().unwrap();
        (leg_enc, leg_ref, tree)
    }

    #[test]
    fn test_settlement_revealed_asset_id() {
        let mut rng = rand::rngs::StdRng::from_entropy();
        let asset_id_0: AssetId = 0;
        let asset_id_1: AssetId = 1;
        let amount_0: Balance = 300;
        let amount_1: Balance = 175;

        let sender_keys = AccountKeys::rand(&mut rng).unwrap();
        let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

        let asset_state_0 = AssetState::new::<()>(asset_id_0, &[], &[]).unwrap();
        let asset_state_1 = AssetState::new::<()>(asset_id_1, &[], &[]).unwrap();

        let mut asset_tree =
            ProverCurveTree::<ASSET_TREE_L, ASSET_TREE_M, AssetTreeConfig>::new(ASSET_TREE_HEIGHT)
                .unwrap();
        asset_tree
            .insert(asset_state_0.commitment().unwrap())
            .unwrap();
        asset_tree
            .insert(asset_state_1.commitment().unwrap())
            .unwrap();
        asset_tree.store_root().unwrap();

        let mut asset_lookup = AssetKeysLookup::new();
        asset_lookup.add(asset_state_0.clone());
        asset_lookup.add(asset_state_1.clone());

        let mut test_with_config = |reveal_0: bool, reveal_1: bool| {
            let settlement = SettlementBuilder::<()>::new(b"test")
                .leg(LegBuilder {
                    sender: sender_keys.public_keys(),
                    receiver: receiver_keys.public_keys(),
                    asset: asset_state_0.clone(),
                    amount: amount_0,
                    config: LegConfig {
                        reveal_asset_id: reveal_0,
                        visibility: PartyVisibility::FullVisibility,
                    },
                    public_enc_keys: vec![],
                })
                .leg(LegBuilder {
                    sender: receiver_keys.public_keys(),
                    receiver: sender_keys.public_keys(),
                    asset: asset_state_1.clone(),
                    amount: amount_1,
                    config: LegConfig {
                        reveal_asset_id: reveal_1,
                        visibility: PartyVisibility::FullVisibility,
                    },
                    public_enc_keys: vec![],
                })
                .encrypt_and_prove(&mut rng, &asset_tree)
                .unwrap();

            assert_eq!(settlement.legs.len(), 2);
            if reveal_0 && reveal_1 {
                assert_eq!(settlement.revealed_asset_ids().len(), 2);
            } else if reveal_0 || reveal_1 {
                assert_eq!(settlement.revealed_asset_ids().len(), 1);
            } else {
                assert_eq!(settlement.revealed_asset_ids().len(), 0);
            }
            if reveal_0 {
                assert!(matches!(
                    settlement.legs[0],
                    AnySettlementLegProof::RevealedAssetId(_)
                ));
            } else {
                assert!(matches!(
                    settlement.legs[0],
                    AnySettlementLegProof::HiddenAssetId(_)
                ));
            }
            if reveal_1 {
                assert!(matches!(
                    settlement.legs[1],
                    AnySettlementLegProof::RevealedAssetId(_)
                ));
            } else {
                assert!(matches!(
                    settlement.legs[1],
                    AnySettlementLegProof::HiddenAssetId(_)
                ));
            }

            settlement
                .verify(asset_tree.root().unwrap(), &asset_lookup, &mut rng)
                .unwrap();

            settlement
                .batched_verify(asset_tree.root().unwrap(), &asset_lookup, &mut rng)
                .unwrap();
        };

        // Both legs revealed
        test_with_config(true, true);
        // One hidden leg, one revealed
        test_with_config(true, false);
        test_with_config(false, true);
        // Both legs hidden
        test_with_config(false, false);
    }

    #[test]
    fn mediator_affirmation_keys_recovered_by_asset_keys() {
        let mut rng = rand::rngs::StdRng::from_entropy();

        let sender_keys = AccountKeys::rand(&mut rng).unwrap();
        let receiver_keys = AccountKeys::rand(&mut rng).unwrap();
        let med1 = AccountKeys::rand(&mut rng).unwrap();
        let med2 = AccountKeys::rand(&mut rng).unwrap();
        let mediators = [
            (med1.acct.public, med1.enc.public),
            (med2.acct.public, med2.enc.public),
        ];

        let asset = AssetState::new::<()>(0, &mediators, &[]).unwrap();
        let mut expected = vec![med1.acct.public, med2.acct.public];
        expected.sort();

        let mut asset_tree =
            ProverCurveTree::<ASSET_TREE_L, ASSET_TREE_M, AssetTreeConfig>::new(ASSET_TREE_HEIGHT)
                .unwrap();
        asset_tree.insert(asset.commitment().unwrap()).unwrap();
        asset_tree.store_root().unwrap();

        let mut leg_with = |reveal_asset_id: bool| {
            let settlement = SettlementBuilder::<()>::new(b"test")
                .leg(LegBuilder {
                    sender: sender_keys.public_keys(),
                    receiver: receiver_keys.public_keys(),
                    asset: asset.clone(),
                    amount: 100,
                    config: LegConfig {
                        reveal_asset_id,
                        visibility: PartyVisibility::FullVisibility,
                    },
                    public_enc_keys: vec![],
                })
                .encrypt_and_prove(&mut rng, &asset_tree)
                .unwrap();
            settlement.legs[0].leg_enc().clone()
        };

        let leg_enc = leg_with(false);

        // Neither index nor affirmation key identifies the caller's key.
        assert!(
            leg_enc
                .mediator_affirmation_keys(&med1.enc, None, None)
                .is_err()
        );
        let (_, role) = leg_enc
            .try_decrypt_with_key(&med1.enc, None, None, None, None)
            .unwrap();
        assert_eq!(
            leg_enc
                .mediator_affirmation_keys(&med1.enc, role.index.map(usize::from), None)
                .unwrap(),
            Some(expected.clone())
        );

        // A mediator learns its index from its own affirmation key.
        assert_eq!(
            leg_enc
                .mediator_affirmation_keys(&med2.enc, None, Some(&med2.acct.public))
                .unwrap(),
            Some(expected.clone())
        );

        // Another mediator's affirmation key works too as every mediator affirmation key is
        // encrypted to every asset encryption key.
        assert_eq!(
            leg_enc
                .mediator_affirmation_keys(&med2.enc, None, Some(&med1.acct.public))
                .unwrap(),
            Some(expected)
        );

        // The sender's encryption key is not an asset key, also not at an asset key's index.
        assert!(matches!(
            leg_enc.mediator_affirmation_keys(&sender_keys.enc, role.index.map(usize::from), None),
            Err(Error::NotAParty)
        ));

        // An asset key at another asset key's index is rejected.
        let (_, med2_role) = leg_enc
            .try_decrypt_with_key(&med2.enc, None, None, None, None)
            .unwrap();
        assert_ne!(med2_role.index, role.index);
        assert!(matches!(
            leg_enc.mediator_affirmation_keys(&med1.enc, med2_role.index.map(usize::from), None),
            Err(Error::NotAParty)
        ));

        // The sender's affirmation key is not a mediator's affirmation key.
        assert!(
            leg_enc
                .mediator_affirmation_keys(&med2.enc, None, Some(&sender_keys.acct.public))
                .is_err()
        );

        // A revealed-asset leg holds no mediator entries.
        let revealed = leg_with(true);
        assert_eq!(
            revealed
                .mediator_affirmation_keys(&med1.enc, None, None)
                .unwrap(),
            None
        );

        // Asset with auditors but no mediators.
        let auditor = AccountKeys::rand(&mut rng).unwrap();
        let asset_no_mediators = AssetState::new::<()>(1, &[], &[auditor.enc.public]).unwrap();
        asset_tree
            .insert(asset_no_mediators.commitment().unwrap())
            .unwrap();
        asset_tree.store_root().unwrap();
        let settlement = SettlementBuilder::<()>::new(b"test")
            .leg(LegBuilder {
                sender: sender_keys.public_keys(),
                receiver: receiver_keys.public_keys(),
                asset: asset_no_mediators,
                amount: 100,
                config: LegConfig {
                    reveal_asset_id: false,
                    visibility: PartyVisibility::FullVisibility,
                },
                public_enc_keys: vec![],
            })
            .encrypt_and_prove(&mut rng, &asset_tree)
            .unwrap();
        let leg_enc = settlement.legs[0].leg_enc().clone();
        assert!(!leg_enc.is_asset_id_revealed().unwrap());

        let (_, role) = leg_enc
            .try_decrypt_with_key(&auditor.enc, None, None, None, None)
            .unwrap();
        assert_eq!(
            leg_enc
                .mediator_affirmation_keys(&auditor.enc, role.index.map(usize::from), None)
                .unwrap(),
            Some(Vec::new())
        );
        // A non-asset key at the auditor's index is still rejected.
        assert!(
            leg_enc
                .mediator_affirmation_keys(&sender_keys.enc, role.index.map(usize::from), None)
                .is_err()
        );
    }

    #[test]
    fn test_settlement_leg_proofs_bind_all_legs() {
        let mut rng = rand::rngs::StdRng::from_entropy();
        let sender_keys = AccountKeys::rand(&mut rng).unwrap();
        let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

        let asset_state_0 = AssetState::new::<()>(0, &[], &[]).unwrap();
        let asset_state_1 = AssetState::new::<()>(1, &[], &[]).unwrap();

        let mut asset_tree =
            ProverCurveTree::<ASSET_TREE_L, ASSET_TREE_M, AssetTreeConfig>::new(ASSET_TREE_HEIGHT)
                .unwrap();
        asset_tree
            .insert(asset_state_0.commitment().unwrap())
            .unwrap();
        asset_tree
            .insert(asset_state_1.commitment().unwrap())
            .unwrap();
        asset_tree.store_root().unwrap();

        let mut asset_lookup = AssetKeysLookup::new();
        asset_lookup.add(asset_state_0.clone());
        asset_lookup.add(asset_state_1.clone());

        for reveal_asset_id in [true, false] {
            let config = LegConfig {
                reveal_asset_id,
                visibility: PartyVisibility::FullVisibility,
            };
            let build = |rng: &mut rand::rngs::StdRng| {
                SettlementBuilder::<()>::new(b"test")
                    .leg(LegBuilder {
                        sender: sender_keys.public_keys(),
                        receiver: receiver_keys.public_keys(),
                        asset: asset_state_0.clone(),
                        amount: 300,
                        config,
                        public_enc_keys: vec![],
                    })
                    .leg(LegBuilder {
                        sender: receiver_keys.public_keys(),
                        receiver: sender_keys.public_keys(),
                        asset: asset_state_1.clone(),
                        amount: 175,
                        config,
                        public_enc_keys: vec![],
                    })
                    .encrypt_and_prove(rng, &asset_tree)
                    .unwrap()
            };
            let settlement = build(&mut rng);
            let other = build(&mut rng);

            settlement
                .verify(asset_tree.root().unwrap(), &asset_lookup, &mut rng)
                .unwrap();
            settlement
                .batched_verify(asset_tree.root().unwrap(), &asset_lookup, &mut rng)
                .unwrap();

            let with_legs = |legs: Vec<AnySettlementLegProof<()>>| SettlementProof::<()> {
                memo: settlement.memo.clone(),
                root_block: settlement.root_block,
                legs: BoundedVec::try_from(legs).unwrap(),
            };
            let rewritten = [
                // Prefix of the settlement.
                with_legs(vec![settlement.legs[0].clone()]),
                // Leg of another settlement with the same memo and root block.
                with_legs(vec![settlement.legs[0].clone(), other.legs[1].clone()]),
                with_legs(vec![settlement.legs[1].clone(), settlement.legs[0].clone()]),
            ];
            for rewritten in rewritten {
                assert!(
                    rewritten
                        .verify(asset_tree.root().unwrap(), &asset_lookup, &mut rng)
                        .is_err()
                );
                assert!(
                    rewritten
                        .batched_verify(asset_tree.root().unwrap(), &asset_lookup, &mut rng)
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn test_sender_affirmation_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx: &[u8] = if reveal_asset_id {
                b"test-sender-affirm-split-revealed"
            } else {
                b"test-sender-affirm-split"
            };
            let mint_amount: Balance = 1000;

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut sender_state, _) = sender_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();
            sender_state.current_state.balance = mint_amount;

            let leaf = sender_state.current_commitment().unwrap();
            let (leg_enc, leg_ref, account_tree) = make_leg_and_tree_with_config(
                &mut rng,
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
                reveal_asset_id,
                leaf,
            );

            let (protocol, device_request) =
                SenderAffirmationHostProtocol::<AccountTreeConfig>::init(
                    &mut rng,
                    &mut sender_state,
                    &leg_ref,
                    &leg_enc,
                    amount,
                    &account_tree,
                )
                .unwrap();

            if reveal_asset_id {
                assert!(device_request.k_asset_ids.is_empty());
            } else {
                assert_eq!(device_request.k_asset_ids.len(), 1);
            }

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;
            let device_response = make_affirmation_device_response(
                &mut rng,
                &sender_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );

            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn test_receiver_affirmation_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx: &[u8] = if reveal_asset_id {
                b"test-receiver-affirm-split-revealed"
            } else {
                b"test-receiver-affirm-split"
            };

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut receiver_state, _) = receiver_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();

            let leaf = receiver_state.current_commitment().unwrap();
            let (leg_enc, leg_ref, account_tree) = make_leg_and_tree_with_config(
                &mut rng,
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
                reveal_asset_id,
                leaf,
            );

            let (protocol, device_request) =
                ReceiverAffirmationHostProtocol::<AccountTreeConfig>::init(
                    &mut rng,
                    &mut receiver_state,
                    &leg_ref,
                    &leg_enc,
                    amount,
                    &account_tree,
                )
                .unwrap();

            if reveal_asset_id {
                assert!(device_request.k_asset_ids.is_empty());
            } else {
                assert_eq!(device_request.k_asset_ids.len(), 1);
            }

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;
            let device_response = make_affirmation_device_response(
                &mut rng,
                &receiver_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );

            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn test_claim_received_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx = b"test-claim-received-split";

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut receiver_state, _) = receiver_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();
            receiver_state.current_state.counter = 1;

            let leaf = receiver_state.current_commitment().unwrap();
            let (leg_enc, leg_ref, account_tree) = make_leg_and_tree_with_config(
                &mut rng,
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
                reveal_asset_id,
                leaf,
            );

            let (protocol, device_request) = ReceiverClaimHostProtocol::<AccountTreeConfig>::init(
                &mut rng,
                &mut receiver_state,
                &leg_ref,
                &leg_enc,
                amount,
                &account_tree,
            )
            .unwrap();

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;

            let device_response = make_affirmation_device_response(
                &mut rng,
                &receiver_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );
            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn test_sender_reverse_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx = b"test-sender-reverse-split";

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut sender_state, _) = sender_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();
            sender_state.current_state.counter = 1;

            let leaf = sender_state.current_commitment().unwrap();
            let (leg_enc, leg_ref, account_tree) = make_leg_and_tree_with_config(
                &mut rng,
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
                reveal_asset_id,
                leaf,
            );

            let (protocol, device_request) =
                SenderRevertAffirmationHostProtocol::<AccountTreeConfig>::init(
                    &mut rng,
                    &mut sender_state,
                    &leg_ref,
                    &leg_enc,
                    amount,
                    &account_tree,
                )
                .unwrap();

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;

            let device_response = make_affirmation_device_response(
                &mut rng,
                &sender_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );
            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn test_sender_counter_update_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx = b"test-sender-counter-update";

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut sender_state, _) = sender_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();
            sender_state.current_state.counter = 1;

            let leaf = sender_state.current_commitment().unwrap();

            let (leg_enc, leg_ref, account_tree) = make_leg_and_tree_with_config(
                &mut rng,
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
                reveal_asset_id,
                leaf,
            );

            let (protocol, device_request) =
                SenderCounterUpdateHostProtocol::<AccountTreeConfig>::init(
                    &mut rng,
                    &mut sender_state,
                    &leg_ref,
                    &leg_enc,
                    amount,
                    &account_tree,
                )
                .unwrap();

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;

            let device_response = make_affirmation_device_response(
                &mut rng,
                &sender_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );
            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn test_receiver_counter_update_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx = b"test-receiver-counter-update";

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut receiver_state, _) = receiver_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();
            receiver_state.current_state.counter = 1;

            let leg = Leg::new(
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
            )
            .unwrap();
            let mut leg_config = LegConfig::default();
            leg_config.reveal_asset_id = reveal_asset_id;
            let (_, leg_enc, _) = leg
                .encrypt(&mut rng, leg_config.into(), vec![], vec![], vec![])
                .unwrap();
            let leg_ref = LegRef::new(SettlementRef([8u8; 32]), 0);

            let mut account_tree =
                ProverCurveTree::<ACCOUNT_TREE_L, ACCOUNT_TREE_M, AccountTreeConfig>::new(
                    ACCOUNT_TREE_HEIGHT,
                )
                .unwrap();
            let leaf = receiver_state
                .current_commitment()
                .unwrap()
                .as_leaf_value()
                .unwrap();
            account_tree.insert(leaf).unwrap();
            account_tree.store_root().unwrap();

            let (protocol, device_request) =
                ReceiverRevertAffirmationHostProtocol::<AccountTreeConfig>::init(
                    &mut rng,
                    &mut receiver_state,
                    &leg_ref,
                    &leg_enc,
                    amount,
                    &account_tree,
                )
                .unwrap();

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;

            let device_response = make_affirmation_device_response(
                &mut rng,
                &receiver_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );
            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn test_instant_sender_affirmation_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx = b"test-instant-sender-affirm";

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut sender_state, _) = sender_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();
            sender_state.current_state.balance = 1000;

            let leaf = sender_state.current_commitment().unwrap();
            let (leg_enc, leg_ref, account_tree) = make_leg_and_tree_with_config(
                &mut rng,
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
                reveal_asset_id,
                leaf,
            );

            let (protocol, device_request) =
                InstantSenderAffirmationHostProtocol::<AccountTreeConfig>::init(
                    &mut rng,
                    &mut sender_state,
                    &leg_ref,
                    &leg_enc,
                    amount,
                    &account_tree,
                )
                .unwrap();

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;

            let device_response = make_affirmation_device_response(
                &mut rng,
                &sender_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );
            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn test_instant_receiver_affirmation_split() {
        let test_with_config = |reveal_asset_id: bool, amount: Balance| {
            let mut rng = rand::thread_rng();
            let asset_id: AssetId = 1;
            let counter: NullifierSkGenCounter = 0;
            let ctx = b"test-instant-receiver-affirm";

            let sender_keys = AccountKeys::rand(&mut rng).unwrap();
            let receiver_keys = AccountKeys::rand(&mut rng).unwrap();

            let (mut receiver_state, _) = receiver_keys
                .init_asset_state(asset_id, counter, ctx)
                .unwrap();

            let leaf = receiver_state.current_commitment().unwrap();
            let (leg_enc, leg_ref, account_tree) = make_leg_and_tree_with_config(
                &mut rng,
                sender_keys.enc.public,
                receiver_keys.enc.public,
                asset_id,
                amount,
                reveal_asset_id,
                leaf,
            );

            let (protocol, device_request) =
                InstantReceiverAffirmationHostProtocol::<AccountTreeConfig>::init(
                    &mut rng,
                    &mut receiver_state,
                    &leg_ref,
                    &leg_enc,
                    amount,
                    &account_tree,
                )
                .unwrap();

            let tree_params = AccountTreeConfig::parameters();
            let comm_re_rand_gen = tree_params.even_parameters.pc_gens().B_blinding;
            let anchor_gen = tree_params.even_parameters.pc_gens().B;

            let device_response = make_affirmation_device_response(
                &mut rng,
                &receiver_keys,
                &device_request,
                comm_re_rand_gen,
                anchor_gen,
            );
            let proof = protocol
                .finish::<_, ()>(&mut rng, &device_response)
                .unwrap();

            let root = account_tree.root().unwrap();
            proof.verify(&leg_enc, &root, &mut rng).unwrap();
        };

        for reveal_asset_id in [false, true] {
            for amount in [300, 0] {
                test_with_config(reveal_asset_id, amount);
            }
        }
    }

    #[test]
    fn failed_proof_restores_pending_state() {
        let mut rng = rand_chacha::ChaCha20Rng::from_seed([11u8; 32]);
        let mut account_tree =
            ProverCurveTree::<ACCOUNT_TREE_L, ACCOUNT_TREE_M, AccountTreeConfig>::new(
                ACCOUNT_TREE_HEIGHT,
            )
            .unwrap();
        let keys = AccountKeys::rand(&mut rng).unwrap();
        let ctx = b"failed_proof_restores_pending_state";
        let (_, mut state) = AccountAssetRegistrationProof::<()>::new(
            &mut rng,
            &keys,
            0,
            0,
            ctx,
            account_tree.params(),
            None,
        )
        .unwrap();
        state.commit_pending_state().unwrap();

        // The account commitment is not in the tree yet, so the proof fails after the state
        // change.
        assert!(
            AssetMintingProof::<(), _>::new(&mut rng, &keys, ctx, &mut state, &account_tree, 10)
                .is_err()
        );
        assert!(state.pending_state.is_none());

        state.mint(5).unwrap();
        let earlier_pending_state = state.pending_state.clone();
        assert!(
            AssetMintingProof::<(), _>::new(&mut rng, &keys, ctx, &mut state, &account_tree, 10)
                .is_err()
        );
        assert_eq!(state.pending_state, earlier_pending_state);

        account_tree
            .insert(state.current_commitment().unwrap().as_leaf_value().unwrap())
            .unwrap();
        let balance = state.current_state.balance;
        AssetMintingProof::<(), _>::new(&mut rng, &keys, ctx, &mut state, &account_tree, 10)
            .unwrap();
        assert_eq!(state.pending_state.unwrap().balance, balance + 10);
    }

    #[test]
    fn failed_batched_topup_restores_pending_states() {
        let mut rng = rand::rngs::StdRng::seed_from_u64(0);
        let ctx = b"failed_batched_topup_restores_pending_states";
        let mut fee_tree =
            ProverCurveTree::<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, FeeAccountTreeConfig>::new(
                FEE_ACCOUNT_TREE_HEIGHT,
            )
            .unwrap();
        let keys: Vec<_> = (0..2)
            .map(|_| AccountKeys::rand(&mut rng).unwrap())
            .collect();
        let states: Vec<_> = keys
            .iter()
            .map(|k| {
                FeeAccountAssetState::new(&mut rng, &k.acct.public, 0, 1000, 0)
                    .unwrap()
                    .0
            })
            .collect();
        // Only the first account is in the tree, so its topup proof succeeds and the second fails.
        fee_tree
            .insert(
                states[0]
                    .current_commitment()
                    .unwrap()
                    .as_leaf_value()
                    .unwrap(),
            )
            .unwrap();
        fee_tree.store_root().unwrap();

        let mut topups: Vec<(&AccountKeyPair, Balance, FeeAccountAssetState)> = keys
            .iter()
            .zip(states)
            .map(|(k, state)| (&k.acct, 500, state))
            .collect();
        assert!(
            BatchedFeeAccountTopupProof::<()>::new(&mut rng, &mut topups, ctx, &fee_tree).is_err()
        );
        assert!(
            topups
                .iter()
                .all(|(_, _, state)| state.pending_state.is_none())
        );
    }

    #[test]
    fn derived_account_keys_register() {
        let mut rng = rand::thread_rng();
        let identity = b"test-identity";

        let keys = [
            AccountKeys::rand(&mut rng).unwrap(),
            AccountKeys::from_seed("seed").unwrap(),
            MasterSeed::from_seed("master-seed-master-seed-master-seed")
                .unwrap()
                .derive_account_keys("seed/0")
                .unwrap(),
        ];

        for k in &keys {
            k.check_consistency().unwrap();
        }
        let mut swapped = keys[0].clone();
        swapped.enc.public = keys[1].enc.public;
        assert!(matches!(
            swapped.check_consistency(),
            Err(Error::InconsistentKeyPair {
                key: KeyPairKind::Encryption,
                reason: KeyPairInconsistency::Mismatch
            })
        ));
        let mut swapped = keys[0].clone();
        swapped.acct.public = keys[1].acct.public;
        assert!(matches!(
            swapped.check_consistency(),
            Err(Error::InconsistentKeyPair {
                key: KeyPairKind::Account,
                reason: KeyPairInconsistency::Mismatch
            })
        ));
        let mut zero = keys[0].clone();
        zero.acct.secret = AccountSecretKey::default();
        zero.acct.public = AccountPublicKey::from_affine(PallasA::zero()).unwrap();
        assert!(matches!(
            zero.check_consistency(),
            Err(Error::InconsistentKeyPair {
                key: KeyPairKind::Account,
                reason: KeyPairInconsistency::ZeroSecret
            })
        ));
        let mut invalid = keys[0].clone();
        invalid.enc.public = EncryptionPublicKey::from_str(&"ff".repeat(32)).unwrap();
        assert!(matches!(
            invalid.check_consistency(),
            Err(Error::InconsistentKeyPair {
                key: KeyPairKind::Encryption,
                reason: KeyPairInconsistency::InvalidPublicKey
            })
        ));

        for k in keys {
            let proof = AccountRegistrationProof::<()>::new(&mut rng, &[k], identity).unwrap();
            proof.verify(identity).unwrap();
            assert!(proof.verify(b"other-identity").is_err());
        }

        let a = MasterSeed::from_seed("master-seed-master-seed-master-seed")
            .unwrap()
            .derive_account_keys("seed/0")
            .unwrap();
        let b = MasterSeed::from_seed("master-seed-master-seed-master-seed")
            .unwrap()
            .derive_account_keys("seed/0")
            .unwrap();
        assert_eq!(a.public_keys(), b.public_keys());
        assert!(MasterSeed::from_seed("master-seed").is_err());
        assert!(MasterSeed::from_seed("0x0707").is_err());
        assert!(MasterSeed::from_seed("0x0g").is_err());
    }
}
