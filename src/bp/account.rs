use ark_pallas::Projective;
use dock_crypto_utils::elgamal::Ciphertext;
use polymesh_dart_bp::account_registration::powers_of_base;
use polymesh_dart_bp::discrete_log::solve_discrete_log_precomputed;
#[cfg(feature = "parallel")]
use rayon::prelude::*;
#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

use codec::{Decode, DecodeWithMemTracking, Encode, MaxEncodedLen};
use scale_info::TypeInfo;

use ark_ec::CurveConfig;
use ark_ff::Zero;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::UniformRand;
use ark_std::vec::Vec;

use bounded_collections::BoundedVec;
use bulletproofs::r1cs::VerificationTuple;
use dock_crypto_utils::randomized_mult_checker::{
    RandomizedMultChecker, RandomizedMultCheckerGuard,
};
use rand_core::{CryptoRng, RngCore};

use polymesh_dart_bp::account::state::AccountCommitmentKeyTrait;
use polymesh_dart_bp::{account as bp_account, account_registration, leg as bp_leg};
use polymesh_dart_common::NullifierSkGenCounter;

use super::*;
use crate::account_reg_split::AccountRegHostProtocol;
use crate::auth_proofs::create_registration_auth_proof_given_randomness;
use crate::device::DeviceGenerators;
use crate::encode::BoundedCanonical;
use crate::*;

pub(crate) type BPAccountState = bp_account::AccountState<PallasA>;
pub(crate) type BPAccountStateCommitment = bp_account::AccountStateCommitment<PallasA>;

pub type AssetCommitmentData =
    bp_leg::AssetData<PallasScalar, VestaScalar, PallasParameters, VestaParameters>;

#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, TypeInfo, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub enum AccountStateUpdateAction {
    AccountAssetRegistration {
        account: AccountPublicKey,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
    },
    AssetMinting {
        account: AccountPublicKey,
        asset_id: AssetId,
        amount: Balance,
        nullifier: AccountStateNullifier,
    },
    SenderAffirmation {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
    ReceiverAffirmation {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
    SenderUpdateCounter {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
    ReceiverClaim {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
    SenderRevertAffirmation {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
    ReceiverRevertAffirmation {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
    InstantSenderAffirmation {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
    InstantReceiverAffirmation {
        nullifier: AccountStateNullifier,
        leg_ref: LegRef,
    },
}

impl AccountStateUpdateAction {
    /// Returns the nullifier if the update action contains one.
    pub fn nullifier(&self) -> Option<AccountStateNullifier> {
        match self {
            AccountStateUpdateAction::AssetMinting { nullifier, .. } => Some(*nullifier),
            AccountStateUpdateAction::SenderAffirmation { nullifier, .. } => Some(*nullifier),
            AccountStateUpdateAction::ReceiverAffirmation { nullifier, .. } => Some(*nullifier),
            AccountStateUpdateAction::SenderUpdateCounter { nullifier, .. } => Some(*nullifier),
            AccountStateUpdateAction::ReceiverClaim { nullifier, .. } => Some(*nullifier),
            AccountStateUpdateAction::SenderRevertAffirmation { nullifier, .. } => Some(*nullifier),
            AccountStateUpdateAction::ReceiverRevertAffirmation { nullifier, .. } => {
                Some(*nullifier)
            }
            AccountStateUpdateAction::InstantSenderAffirmation { nullifier, .. } => {
                Some(*nullifier)
            }
            AccountStateUpdateAction::InstantReceiverAffirmation { nullifier, .. } => {
                Some(*nullifier)
            }
            _ => None,
        }
    }
}

pub trait AccountStateUpdate {
    fn account_state_commitment(&self) -> AccountStateCommitment;
    fn nullifier(&self) -> AccountStateNullifier;
    fn root_block(&self) -> BlockNumber;
    fn update_action(&self) -> AccountStateUpdateAction;
}

#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "sqlx", derive(sqlx::FromRow))]
pub struct AccountState {
    pub keys: AccountPublicKeys,
    pub balance: Balance,
    pub counter: PendingTxnCounter,
    pub identity: WrappedCanonical<PallasScalar>,
    pub asset_id: AssetId,
    pub rho: WrappedCanonical<PallasScalar>,
    pub current_rho: WrappedCanonical<PallasScalar>,
    pub randomness: WrappedCanonical<PallasScalar>,
    pub current_randomness: WrappedCanonical<PallasScalar>,
}

impl AccountState {
    pub fn bp_state(&self) -> Result<(BPAccountState, BPAccountStateCommitment), Error> {
        let state = BPAccountState {
            pk_aff: self.keys.acct.get_affine()?,
            pk_enc: self.keys.enc.get_affine()?,
            id: self.identity.decode()?,
            balance: self.balance,
            counter: self.counter,
            asset_id: self.asset_id,
            rho: self.rho.decode()?,
            current_rho: self.current_rho.decode()?,
            randomness: self.randomness.decode()?,
            current_randomness: self.current_randomness.decode()?,
        };
        let commitment = state.commit(dart_gens().account_comm_key())?;
        Ok((state, commitment))
    }

    pub fn commitment(&self) -> Result<AccountStateCommitment, Error> {
        let (_state, commitment) = self.bp_state()?;
        AccountStateCommitment::from_affine(commitment.0)
    }

    pub fn nullifier(&self) -> Result<AccountStateNullifier, Error> {
        let account_comm_key = dart_gens().account_comm_key();
        let current_rho = self.current_rho.decode()?;
        let nullifier = (account_comm_key.current_rho_gen() * current_rho).into();
        AccountStateNullifier::from_affine(nullifier)
    }
}

impl TryFrom<BPAccountState> for AccountState {
    type Error = Error;

    fn try_from(state: BPAccountState) -> Result<Self, Self::Error> {
        Ok(Self {
            keys: AccountPublicKeys {
                acct: AccountPublicKey::from_affine(state.pk_aff)?,
                enc: EncryptionPublicKey::from_affine(state.pk_enc)?,
            },
            balance: state.balance,
            counter: state.counter,
            asset_id: state.asset_id,
            identity: WrappedCanonical::wrap(&state.id)?,
            rho: WrappedCanonical::wrap(&state.rho)?,
            current_rho: WrappedCanonical::wrap(&state.current_rho)?,
            randomness: WrappedCanonical::wrap(&state.randomness)?,
            current_randomness: WrappedCanonical::wrap(&state.current_randomness)?,
        })
    }
}

#[derive(
    Copy,
    Clone,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    Debug,
    PartialEq,
    Eq,
    Hash,
    PartialOrd,
    Ord,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct AccountStateNullifier(CompressedAffine);

impl AccountStateNullifier {
    pub fn from_affine(affine: PallasA) -> Result<Self, Error> {
        Ok(Self(CompressedAffine::try_from(affine)?))
    }

    pub fn get_affine(&self) -> Result<PallasA, Error> {
        Ok(PallasA::try_from(&self.0)?)
    }
}

#[derive(
    Copy,
    Clone,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    TypeInfo,
    Debug,
    PartialEq,
    Eq,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
pub struct AccountStateCommitment(CompressedAffine);

impl AccountStateCommitment {
    pub fn from_affine(affine: PallasA) -> Result<Self, Error> {
        Ok(Self(CompressedAffine::try_from(affine)?))
    }

    pub fn get_affine(&self) -> Result<PallasA, Error> {
        Ok(PallasA::try_from(&self.0)?)
    }

    pub fn as_leaf_value(&self) -> Result<CompressedLeafValue<AccountTreeConfig>, Error> {
        Ok(self.0.into())
    }

    pub fn as_commitment(&self) -> Result<BPAccountStateCommitment, Error> {
        Ok(bp_account::AccountStateCommitment(self.get_affine()?))
    }
}

impl From<CompressedLeafValue<AccountTreeConfig>> for AccountStateCommitment {
    fn from(ca: CompressedLeafValue<AccountTreeConfig>) -> Self {
        Self(ca.into())
    }
}

impl From<CompressedAffine> for AccountStateCommitment {
    fn from(ca: CompressedAffine) -> Self {
        Self(ca)
    }
}

impl From<AccountStateCommitment> for CompressedAffine {
    fn from(asc: AccountStateCommitment) -> Self {
        asc.0
    }
}

#[derive(Clone, Debug)]
pub struct AccountAssetStateChange {
    pub current_state: BPAccountState,
    pub current_commitment: BPAccountStateCommitment,
    pub new_state: BPAccountState,
    pub new_commitment: BPAccountStateCommitment,
}

impl AccountAssetStateChange {
    pub fn commitment(&self) -> Result<AccountStateCommitment, Error> {
        AccountStateCommitment::from_affine(self.new_commitment.0)
    }

    pub fn get_path<
        C: CurveTreeConfig<
                F0 = <PallasParameters as CurveConfig>::ScalarField,
                F1 = <VestaParameters as CurveConfig>::ScalarField,
                P0 = PallasParameters,
                P1 = VestaParameters,
            >,
    >(
        &self,
        tree_lookup: &impl CurveTreeLookup<ACCOUNT_TREE_L, ACCOUNT_TREE_M, C>,
    ) -> Result<CurveTreePath<ACCOUNT_TREE_L, C>, Error> {
        tree_lookup.get_path_to_leaf(CompressedLeafValue::from_affine(self.current_commitment.0)?)
    }
}

#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct AccountAssetState {
    /// State whose commitment is the account's latest leaf in the curve tree. Every new proof
    /// spends this state.
    pub current_state: AccountState,
    /// State after the last successful proof, set by that proof and awaiting the transaction's
    /// result. `commit_pending_state` makes it `current_state` once the chain accepts the
    /// transaction; set it to `None` if the chain rejects it. A failed proof leaves it unchanged,
    /// and a new proof replaces it.
    pub pending_state: Option<AccountState>,
}

impl AccountAssetState {
    pub fn new(
        keys: &AccountKeys,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        identity: &[u8],
    ) -> Result<(Self, PallasScalar), Error> {
        let (current_state, rho_randomness) = keys.account_state(asset_id, counter, identity)?;
        Ok((
            Self {
                current_state,
                pending_state: None,
            },
            rho_randomness,
        ))
    }

    pub fn current_commitment(&self) -> Result<AccountStateCommitment, Error> {
        self.current_state.commitment()
    }

    pub fn asset_id(&self) -> AssetId {
        self.current_state.asset_id
    }

    pub fn pk_aff(&self) -> AccountPublicKey {
        self.current_state.keys.acct
    }

    pub fn pk_enc(&self) -> EncryptionPublicKey {
        self.current_state.keys.enc
    }

    pub fn bp_current_state(&self) -> Result<(BPAccountState, BPAccountStateCommitment), Error> {
        self.current_state.bp_state()
    }

    fn state_change(
        &self,
        update: impl FnOnce(&BPAccountState) -> Result<BPAccountState, Error>,
    ) -> Result<AccountAssetStateChange, Error> {
        let (current_state, current_commitment) = self.bp_current_state()?;

        // Update the state.
        let new_state = update(&current_state)?;
        let new_commitment = new_state.commit(dart_gens().account_comm_key())?;

        Ok(AccountAssetStateChange {
            current_state,
            current_commitment,
            new_state,
            new_commitment,
        })
    }

    pub fn mint(&self, amount: Balance) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_mint(amount)?))
    }

    pub fn get_sender_affirm_state(
        &self,
        amount: Balance,
    ) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_send(amount)?))
    }

    pub fn get_receiver_affirm_state(&self) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_receive()))
    }

    pub fn get_instant_sender_affirm_state(
        &self,
        amount: Balance,
    ) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_irreversible_send(amount)?))
    }

    pub fn get_instant_receiver_affirm_state(
        &self,
        amount: Balance,
    ) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_irreversible_receive(amount)?))
    }

    pub fn get_state_for_claiming_received(
        &self,
        amount: Balance,
    ) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_claiming_received(amount)?))
    }

    pub fn get_state_for_reversing_send(
        &self,
        amount: Balance,
    ) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_reversing_send(amount)?))
    }

    pub fn get_state_for_decreasing_counter(&self) -> Result<AccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_decreasing_counter(None)?))
    }

    /// Sets the pending state to `new_state`, the state after a proof made from `old_state`.
    /// Errors with `AccountStateChanged` if the current state is not `old_state`.
    pub fn set_pending_state(
        &mut self,
        old_state: &AccountState,
        new_state: AccountState,
    ) -> Result<(), Error> {
        if &self.current_state != old_state {
            return Err(Error::AccountStateChanged);
        }
        self.pending_state = Some(new_state);
        Ok(())
    }

    pub fn commit_pending_state(&mut self) -> Result<bool, Error> {
        match self.pending_state.take() {
            Some(pending_state) => {
                self.current_state = pending_state;
                Ok(true)
            }
            None => Ok(false),
        }
    }
}

/// Batched account asset registration proof.
///
/// This is used to register multiple account/asset pairs in a single proof.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct BatchedAccountAssetRegistrationProof<T: DartLimits = ()> {
    pub proofs: BoundedVec<AccountAssetRegistrationProof<T>, T::MaxAccountAssetRegProofs>,
}

impl<T: DartLimits> BatchedAccountAssetRegistrationProof<T> {
    /// Generate a new batched account asset registration proof.
    #[cfg(feature = "parallel")]
    pub fn new<R: RngCore + CryptoRng + Sync + Send + Clone>(
        rng: &mut R,
        account_assets: &[(
            AccountKeys,
            AssetId,
            NullifierSkGenCounter,
            Option<EncryptionPublicKey>,
        )],
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
    ) -> Result<(Self, Vec<AccountAssetState>), Error> {
        use rand_chacha::ChaChaRng;
        use rand_core::SeedableRng;
        let rngs: Vec<ChaChaRng> = (0..account_assets.len())
            .map(|_| {
                let mut buf = [0_u8; 32];
                rng.fill_bytes(&mut buf);
                ChaChaRng::from_seed(buf)
            })
            .collect();
        let proofs_and_states = account_assets
            .par_iter()
            .zip(rngs.into_par_iter())
            .with_min_len(4)
            .map(|((account, asset_id, counter, pk_t), mut rng)| {
                AccountAssetRegistrationProof::new(
                    &mut rng,
                    account,
                    *asset_id,
                    *counter,
                    identity,
                    tree_params,
                    *pk_t,
                )
            })
            .collect::<Result<Vec<_>, Error>>()?;

        let mut proofs = BoundedVec::with_bounded_capacity(account_assets.len());
        let mut states = Vec::with_capacity(account_assets.len());

        for (proof, state) in proofs_and_states {
            proofs
                .try_push(proof)
                .map_err(|_| Error::TooManyAccountAssetRegProofs)?;
            states.push(state);
        }

        Ok((Self { proofs }, states))
    }

    /// Generate a new batched account asset registration proof.
    #[cfg(not(feature = "parallel"))]
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        account_assets: &[(
            AccountKeys,
            AssetId,
            NullifierSkGenCounter,
            Option<EncryptionPublicKey>,
        )],
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
    ) -> Result<(Self, Vec<AccountAssetState>), Error> {
        let mut proofs = BoundedVec::with_bounded_capacity(account_assets.len());
        let mut states = Vec::with_capacity(account_assets.len());

        for (account, asset_id, counter, pk_t) in account_assets {
            let (proof, state) = AccountAssetRegistrationProof::new(
                rng,
                account,
                *asset_id,
                *counter,
                identity,
                tree_params,
                *pk_t,
            )?;
            proofs
                .try_push(proof)
                .map_err(|_| Error::TooManyAccountAssetRegProofs)?;
            states.push(state);
        }

        Ok((Self { proofs }, states))
    }

    /// Verify the batched account asset registration proof.
    #[cfg(feature = "parallel")]
    pub fn verify<R: RngCore + CryptoRng + Sync + Send + Clone>(
        &self,
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        rng: &mut R,
        asset_lookup: &AssetPkTLookup,
    ) -> Result<(), Error> {
        if self.proofs.len() == 0 {
            return Ok(());
        }
        self.proofs
            .par_iter()
            .map_init(
                || rng.clone(),
                |rng, proof| proof.verify(identity, tree_params, rng, asset_lookup),
            )
            .collect::<Result<(), Error>>()?;
        Ok(())
    }

    /// Verify the batched account asset registration proof.
    #[cfg(not(feature = "parallel"))]
    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        rng: &mut R,
        asset_lookup: &AssetPkTLookup,
    ) -> Result<(), Error> {
        for proof in &self.proofs {
            proof.verify(identity, tree_params, rng, asset_lookup)?;
        }
        Ok(())
    }

    /// Verify the batched account asset registration proof.
    #[cfg(feature = "parallel")]
    pub fn batched_verify<R: RngCore + CryptoRng + Sync + Send + Clone>(
        &self,
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        rng: &mut R,
        asset_lookup: &AssetPkTLookup,
    ) -> Result<(), Error> {
        if self.proofs.len() < 2 {
            return self.verify(identity, tree_params, rng, asset_lookup);
        }

        let tuples = self
            .proofs
            .par_iter()
            .map_init(
                || rng.clone(),
                |rng, proof| {
                    let guard = RandomizedMultCheckerGuard::new(PallasScalar::rand(rng));
                    guard.with_err(Error::RMCVerifyError, |rmc| {
                        proof.batched_verify(identity, tree_params, rng, asset_lookup, rmc)
                    })
                },
            )
            .collect::<Result<Vec<_>, Error>>()?;

        bulletproofs::r1cs::batch_verify_with_rng(
            tuples,
            tree_params.even_parameters.pc_gens(),
            tree_params.even_parameters.bp_gens(),
            rng,
        )?;

        Ok(())
    }

    /// Verify the batched account asset registration proof.
    #[cfg(not(feature = "parallel"))]
    pub fn batched_verify<R: RngCore + CryptoRng + Sync + Send + Clone>(
        &self,
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        rng: &mut R,
        asset_lookup: &AssetPkTLookup,
    ) -> Result<(), Error> {
        if self.proofs.len() < 2 {
            return self.verify(identity, tree_params, rng, asset_lookup);
        }
        let mut tuples = Vec::with_capacity(self.proofs.len());

        let guard = RandomizedMultCheckerGuard::new(PallasScalar::rand(rng));
        guard.with_err(Error::RMCVerifyError, |rmc| {
            for proof in &self.proofs {
                let tuple = proof.batched_verify(identity, tree_params, rng, asset_lookup, rmc)?;
                tuples.push(tuple);
            }
            Ok(())
        })?;

        bulletproofs::r1cs::batch_verify_with_rng(
            tuples,
            tree_params.even_parameters.pc_gens(),
            tree_params.even_parameters.bp_gens(),
            rng,
        )?;

        Ok(())
    }

    /// Get the number of proofs in the batch.
    pub fn len(&self) -> usize {
        self.proofs.len()
    }
}

pub const ACCOUNT_CHUNK_BITS: usize = 37;
pub const ACCOUNT_NUM_CHUNKS: usize = 7;

pub(crate) type BPRegTxnProof =
    account_registration::RegTxnProof<PallasA, ACCOUNT_CHUNK_BITS, ACCOUNT_NUM_CHUNKS>;
pub(crate) type BPEncryptedScalar =
    account_registration::EncryptedScalar<PallasA, ACCOUNT_CHUNK_BITS, ACCOUNT_NUM_CHUNKS>;

/// Account asset registration proof.  Report section 5.1.3 "Account Registration".
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct AccountAssetRegistrationProof<T: DartLimits = ()> {
    pub account: AccountPublicKeys,
    pub asset_id: AssetId,
    pub counter: NullifierSkGenCounter,
    pub account_state_commitment: AccountStateCommitment,

    pub(crate) inner: BoundedCanonical<BPRegTxnProof, T::MaxInnerProofSize>,
}

impl<T: DartLimits> AccountAssetRegistrationProof<T> {
    /// Generate a new account state for an asset and a registration proof for it.
    ///
    /// `pk_t` is the asset issuer's force-transfer encryption key, needed to support account
    /// freezing and force transfers for regulatory compliance; pass `None` if not required.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        keys: &AccountKeys,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        pk_t: Option<EncryptionPublicKey>,
    ) -> Result<(Self, AccountAssetState), Error> {
        let (account_state, rho_randomness) = keys.init_asset_state(asset_id, counter, identity)?;

        let (protocol, device_request) = AccountRegHostProtocol::init(
            rng,
            &account_state,
            rho_randomness,
            counter,
            identity,
            pk_t,
        )?;

        let (bp_account, _) = account_state.bp_current_state()?;
        let device_response = create_registration_auth_proof_given_randomness(
            rng,
            &keys.into(),
            bp_account.randomness(),
            rho_randomness,
            &device_request,
            &DeviceGenerators::from_host_given_pc_gens(tree_params.even_parameters.pc_gens()),
        )?;

        let proof = protocol.finish(rng, &device_response, tree_params)?;
        Ok((proof, account_state))
    }

    /// Verifies the account asset registration proof against the provided public key, asset ID, and account state commitment.
    ///
    /// `pk_t` must match the key (if any) passed to `new` when the proof was generated.
    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        rng: &mut R,
        asset_lookup: &AssetPkTLookup,
    ) -> Result<(), Error> {
        let pk_t = asset_lookup.get(self.asset_id).cloned();
        let proof = self.inner.decode()?;
        let params = poseidon_params();
        let id = hash_identity::<PallasScalar>(identity);
        let t = force_transfer_encryption_params(pk_t)?;

        RandomizedMultCheckerGuard::new(PallasScalar::rand(rng)).with_err(
            Error::RMCVerifyError,
            |rmc| {
                proof.verify_split(
                    rng,
                    id,
                    self.account.acct.get_affine()?,
                    self.account.enc.get_affine()?,
                    self.asset_id,
                    &self.account_state_commitment.as_commitment()?,
                    self.counter,
                    identity,
                    dart_gens().account_comm_key(),
                    tree_params.even_parameters.pc_gens(),
                    tree_params.even_parameters.bp_gens(),
                    &params.params,
                    t,
                    Some(rmc),
                )?;
                Ok(())
            },
        )?;
        Ok(())
    }

    /// Verify this registration proof inside a batch of proofs.
    pub(crate) fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        identity: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        rng: &mut R,
        asset_lookup: &AssetPkTLookup,
        rmc: &mut RandomizedMultChecker<PallasA>,
    ) -> Result<VerificationTuple<PallasA>, Error> {
        let pk_t = asset_lookup.get(self.asset_id).cloned();
        let proof = self.inner.decode()?;
        let params = poseidon_params();
        let id = hash_identity::<PallasScalar>(identity);
        let t = force_transfer_encryption_params(pk_t)?;

        let tuples = proof.verify_split_and_return_tuples(
            rng,
            id,
            self.account.acct.get_affine()?,
            self.account.enc.get_affine()?,
            self.asset_id,
            &self.account_state_commitment.as_commitment()?,
            self.counter,
            identity,
            dart_gens().account_comm_key(),
            tree_params.even_parameters.pc_gens(),
            tree_params.even_parameters.bp_gens(),
            &params.params,
            t,
            Some(rmc),
        )?;

        Ok(tuples)
    }

    /// Whether this proof escrows `rho`/`randomness` to the asset issuer's force-transfer key.
    pub fn has_encrypted_state(&self) -> Result<bool, Error> {
        Ok(self.inner.decode()?.partial.encryption_for_T.is_some())
    }

    /// Returns the encrypted `rho`/`randomness` state, wrapped for opaque SCALE storage, if present.
    pub fn get_encrypted_state(
        &self,
    ) -> Result<Option<WrappedCanonical<EncryptedAccountState>>, Error> {
        let proof = self.inner.decode()?;
        let Some(enc) = proof.partial.encryption_for_T else {
            return Ok(None);
        };
        let state = EncryptedAccountState {
            rho: enc.encrypted_rho.into(),
            randomness: enc.encrypted_randomness.into(),
        };
        Ok(Some(WrappedCanonical::wrap(&state)?))
    }
}

#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct EncryptedScalar {
    pub ciphertexts: [Ciphertext<PallasA>; ACCOUNT_NUM_CHUNKS],
}

impl EncryptedScalar {
    pub fn decrypt(
        &self,
        sk: &EncryptionSecretKey,
        enc_gen: Projective,
    ) -> Result<PallasScalar, Error> {
        let max = 1_u64 << ACCOUNT_CHUNK_BITS;
        let chunks = self
            .ciphertexts
            .iter()
            .enumerate()
            .map(|(_i, c)| {
                let e = c.decrypt(&sk.0.0).into_group();
                solve_discrete_log_precomputed(max, enc_gen, e)
                    .map(|d| PallasScalar::from(d))
                    .ok_or(Error::CryptoError("Failed to decrypt scalar".into()))
            })
            .collect::<Vec<_>>();
        let powers = powers_of_base::<PallasScalar, ACCOUNT_CHUNK_BITS, ACCOUNT_NUM_CHUNKS>();
        let mut reconstructed = PallasScalar::zero();
        for (i, c) in chunks.into_iter().enumerate() {
            reconstructed += c? * powers[i];
        }
        Ok(reconstructed)
    }
}

impl From<BPEncryptedScalar> for EncryptedScalar {
    fn from(enc: BPEncryptedScalar) -> Self {
        Self {
            ciphertexts: enc.ciphertexts,
        }
    }
}

/// The encrypted `rho`/`randomness` values escrowed to the asset issuer's force-transfer key `pk_T`.
///
/// Only the holder of the matching force-transfer secret key can decode and decrypt these values.
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct EncryptedAccountState {
    pub rho: EncryptedScalar,
    pub randomness: EncryptedScalar,
}

impl EncryptedAccountState {
    /// Decrypts the escrowed `(rho, randomness)` pair using the force-transfer secret key.
    pub fn decrypt(
        &self,
        sk_t: &EncryptionSecretKey,
    ) -> Result<(PallasScalar, PallasScalar), Error> {
        let enc_gen = dart_gens().force_transfer_enc_gen().into_group();
        let rho = self.rho.decrypt(sk_t, enc_gen)?;
        let randomness = self.randomness.decrypt(sk_t, enc_gen)?;
        Ok((rho, randomness))
    }
}
