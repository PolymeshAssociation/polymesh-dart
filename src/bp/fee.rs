use dock_crypto_utils::transcript::Transcript as _;
#[cfg(feature = "parallel")]
use rayon::prelude::*;
#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

use ark_ec::short_weierstrass::Affine;
use ark_std::string::ToString;
use ark_std::vec::Vec;
use bulletproofs::r1cs::{ConstraintSystem as _, VerificationTuple};
use curve_tree_relations::curve_tree::Root;

use bounded_collections::BoundedVec;
use codec::{Decode, DecodeWithMemTracking, Encode, MaxEncodedLen};
use scale_info::TypeInfo;

use rand_core::{CryptoRng, RngCore};

use super::encode::*;
use super::*;
use crate::auth_proofs::{
    create_fee_account_auth_proof, create_fee_account_registration_auth_proof_given_randomness,
    create_fee_payment_auth_proof,
};
use crate::device::DeviceGenerators;
use crate::fee_split::{FeeRegHostProtocol, FeeTopupHostProtocol};
use crate::*;
use dock_crypto_utils::randomized_mult_checker::{
    PairRandomizedMultCheckerGuard, RandomizedMultChecker, RandomizedMultCheckerGuard,
};
use polymesh_dart_bp::util::{batch_verify_bp_with_rng, serialize_challenge};
use polymesh_dart_bp::{AUTH_PROOF_LABEL, TXN_CHALLENGE_LABEL, fee_account as bp_fee_account};
use polymesh_dart_common::NullifierSkGenCounter;

type BPFeeAccountState = bp_fee_account::FeeAccountState<PallasA>;
type BPFeeAccountStateCommitment = bp_fee_account::FeeAccountStateCommitment<PallasA>;

/// Canonical submission context for proofs bound to a relayer batch's spent fee state.
/// Snapshot the nullifier before generating batch proofs and reuse that state for payment.
pub fn relayer_batch_proof_context(nullifier: &FeeAccountStateNullifier) -> Vec<u8> {
    (b"polymesh/dart/submission/v1".as_slice(), 1u8, nullifier).encode()
}

/// Canonical submission context for proofs bound to the account that submits a batch without a
/// relayer, such as an instant or batched settlement. The runtime passes the signer's
/// `AccountId32`, which encodes as its 32 raw bytes, so clients must pass an `AccountId32` or
/// `[u8; 32]`.
pub fn non_relayer_batch_proof_context<AccountId: Encode>(account: &AccountId) -> Vec<u8> {
    (b"polymesh/dart/submission/v1".as_slice(), 2u8, account).encode()
}

#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, TypeInfo, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub enum FeeAccountStateUpdateAction {
    FeeAccountRegistration {
        account: AccountPublicKey,
        asset_id: AssetId,
        amount: Balance,
    },
    FeeAccountTopup {
        account: AccountPublicKey,
        asset_id: AssetId,
        amount: Balance,
        nullifier: FeeAccountStateNullifier,
    },
    FeePayment {
        asset_id: AssetId,
        amount: Balance,
        nullifier: FeeAccountStateNullifier,
    },
}

impl FeeAccountStateUpdateAction {
    /// Returns the nullifier associated with the update action, if any.
    pub fn nullifier(&self) -> Option<&FeeAccountStateNullifier> {
        match self {
            FeeAccountStateUpdateAction::FeeAccountRegistration { .. } => None,
            FeeAccountStateUpdateAction::FeeAccountTopup { nullifier, .. } => Some(nullifier),
            FeeAccountStateUpdateAction::FeePayment { nullifier, .. } => Some(nullifier),
        }
    }
}

pub trait FeeAccountStateUpdate {
    fn account_state_commitment(&self) -> FeeAccountStateCommitment;
    fn update_action(&self) -> FeeAccountStateUpdateAction;
}

#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "sqlx", derive(sqlx::FromRow))]
pub struct FeeAccountState {
    pub pk: AccountPublicKey,
    pub balance: Balance,
    pub asset_id: AssetId,
    pub initial_rho: WrappedCanonical<PallasScalar>,
    pub initial_randomness: WrappedCanonical<PallasScalar>,
    pub rho: WrappedCanonical<PallasScalar>,
    pub randomness: WrappedCanonical<PallasScalar>,
}

impl FeeAccountState {
    /// Returns `(FeeAccountState, rho_randomness)` where `rho_randomness` is needed for the registration proof.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        account: &AccountPublicKey,
        asset_id: AssetId,
        balance: Balance,
        counter: NullifierSkGenCounter,
    ) -> Result<(Self, PallasScalar), Error> {
        let (bp_state, rho_randomness) = BPFeeAccountState::new(
            rng,
            account.get_affine()?,
            balance,
            asset_id,
            counter,
            &poseidon_params().params,
        )?;
        Ok((bp_state.try_into()?, rho_randomness))
    }

    pub fn new_given_randomness(
        account: &AccountPublicKey,
        asset_id: AssetId,
        balance: Balance,
        counter: NullifierSkGenCounter,
        randomness: PallasScalar,
        rho_randomness: PallasScalar,
    ) -> Result<Self, Error> {
        let bp_state = BPFeeAccountState::new_given_randomness(
            account.get_affine()?,
            balance,
            asset_id,
            counter,
            randomness,
            rho_randomness,
            &poseidon_params().params,
        )?;
        bp_state.try_into()
    }

    pub fn bp_state(&self) -> Result<(BPFeeAccountState, BPFeeAccountStateCommitment), Error> {
        let state = BPFeeAccountState {
            pk: self.pk.get_affine()?,
            balance: self.balance,
            asset_id: self.asset_id,
            initial_rho: self.initial_rho.decode()?,
            initial_randomness: self.initial_randomness.decode()?,
            rho: self.rho.decode()?,
            randomness: self.randomness.decode()?,
        };
        let commitment = state.commit(&dart_gens().account_comm_key())?;
        Ok((state, commitment))
    }

    pub fn commitment(&self) -> Result<FeeAccountStateCommitment, Error> {
        let (_state, commitment) = self.bp_state()?;
        FeeAccountStateCommitment::from_affine(commitment.0)
    }

    pub fn nullifier(&self) -> Result<FeeAccountStateNullifier, Error> {
        let account_comm_key = dart_gens().account_comm_key();
        let rho = self.rho.decode()?;
        let nullifier = (account_comm_key.current_rho_gen() * rho).into();
        FeeAccountStateNullifier::from_affine(nullifier)
    }
}

impl TryFrom<BPFeeAccountState> for FeeAccountState {
    type Error = Error;

    fn try_from(state: BPFeeAccountState) -> Result<Self, Self::Error> {
        Ok(Self {
            pk: AccountPublicKey::from_affine(state.pk)?,
            balance: state.balance,
            asset_id: state.asset_id,
            initial_rho: WrappedCanonical::wrap(&state.initial_rho)?,
            initial_randomness: WrappedCanonical::wrap(&state.initial_randomness)?,
            rho: WrappedCanonical::wrap(&state.rho)?,
            randomness: WrappedCanonical::wrap(&state.randomness)?,
        })
    }
}

#[derive(
    Copy,
    Clone,
    Default,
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
pub struct FeeAccountStateNullifier(CompressedAffine);

impl FeeAccountStateNullifier {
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
pub struct FeeAccountStateCommitment(CompressedAffine);

impl FeeAccountStateCommitment {
    pub fn from_affine(affine: PallasA) -> Result<Self, Error> {
        Ok(Self(CompressedAffine::try_from(affine)?))
    }

    pub fn get_affine(&self) -> Result<PallasA, Error> {
        Ok(PallasA::try_from(&self.0)?)
    }

    pub fn as_leaf_value(&self) -> Result<CompressedLeafValue<FeeAccountTreeConfig>, Error> {
        Ok(self.0.into())
    }

    pub fn as_commitment(&self) -> Result<BPFeeAccountStateCommitment, Error> {
        Ok(bp_fee_account::FeeAccountStateCommitment(
            self.get_affine()?,
        ))
    }
}

impl From<CompressedLeafValue<FeeAccountTreeConfig>> for FeeAccountStateCommitment {
    fn from(ca: CompressedLeafValue<FeeAccountTreeConfig>) -> Self {
        Self(ca.into())
    }
}

impl From<CompressedAffine> for FeeAccountStateCommitment {
    fn from(ca: CompressedAffine) -> Self {
        Self(ca)
    }
}

impl From<FeeAccountStateCommitment> for CompressedAffine {
    fn from(asc: FeeAccountStateCommitment) -> Self {
        asc.0
    }
}

#[derive(Clone, Debug)]
pub struct FeeAccountAssetStateChange {
    pub current_state: BPFeeAccountState,
    pub current_commitment: BPFeeAccountStateCommitment,
    pub new_state: BPFeeAccountState,
    pub new_commitment: BPFeeAccountStateCommitment,
}

impl FeeAccountAssetStateChange {
    pub fn commitment(&self) -> Result<FeeAccountStateCommitment, Error> {
        FeeAccountStateCommitment::from_affine(self.new_commitment.0)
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
        tree_lookup: &impl CurveTreeLookup<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<CurveTreePath<FEE_ACCOUNT_TREE_L, C>, Error> {
        tree_lookup.get_path_to_leaf(CompressedLeafValue::from_affine(self.current_commitment.0)?)
    }
}

#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct FeeAccountAssetState {
    /// State whose commitment is the account's latest leaf in the curve tree. Every new proof
    /// spends this state.
    pub current_state: FeeAccountState,
    /// State after the last state change, awaiting the result of the transaction carrying its
    /// proof. A state change sets it and a new one replaces it. A proof constructor that errors
    /// restores the value it had before the call, except after `init` of a host split protocol. `commit_pending_state` makes it
    /// `current_state` once the chain accepts the transaction; set it to `None` if the chain
    /// rejects it.
    pub pending_state: Option<FeeAccountState>,
}

impl FeeAccountAssetState {
    /// Returns `(FeeAccountAssetState, rho_randomness)` where `rho_randomness` is needed for the registration proof.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        account: &AccountPublicKey,
        asset_id: AssetId,
        balance: Balance,
        counter: NullifierSkGenCounter,
    ) -> Result<(Self, PallasScalar), Error> {
        let (current_state, rho_randomness) =
            FeeAccountState::new(rng, account, asset_id, balance, counter)?;
        Ok((
            Self {
                current_state,
                pending_state: None,
            },
            rho_randomness,
        ))
    }

    pub fn new_given_randomness(
        account: &AccountPublicKey,
        asset_id: AssetId,
        balance: Balance,
        counter: NullifierSkGenCounter,
        randomness: PallasScalar,
        rho_randomness: PallasScalar,
    ) -> Result<Self, Error> {
        let current_state = FeeAccountState::new_given_randomness(
            account,
            asset_id,
            balance,
            counter,
            randomness,
            rho_randomness,
        )?;
        Ok(Self {
            current_state,
            pending_state: None,
        })
    }

    pub fn current_commitment(&self) -> Result<FeeAccountStateCommitment, Error> {
        self.current_state.commitment()
    }

    pub fn asset_id(&self) -> AssetId {
        self.current_state.asset_id
    }

    pub fn pk(&self) -> AccountPublicKey {
        self.current_state.pk
    }

    pub fn bp_current_state(
        &self,
    ) -> Result<(BPFeeAccountState, BPFeeAccountStateCommitment), Error> {
        self.current_state.bp_state()
    }

    fn state_change(
        &mut self,
        update: impl FnOnce(&BPFeeAccountState) -> Result<BPFeeAccountState, Error>,
    ) -> Result<FeeAccountAssetStateChange, Error> {
        let (current_state, current_commitment) = self.bp_current_state()?;

        // Update the state.
        let new_state = update(&current_state)?;
        let new_commitment = new_state.commit(&dart_gens().account_comm_key())?;

        // Set the pending state.
        self.pending_state = Some(new_state.clone().try_into()?);

        Ok(FeeAccountAssetStateChange {
            current_state,
            current_commitment,
            new_state,
            new_commitment,
        })
    }

    pub fn topup(&mut self, amount: Balance) -> Result<FeeAccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_topup(amount)?))
    }

    pub fn get_payment_state(
        &mut self,
        amount: Balance,
    ) -> Result<FeeAccountAssetStateChange, Error> {
        self.state_change(|state| Ok(state.get_state_for_payment(amount)?))
    }

    /// Runs `f` and, if it errors, restores `pending_state` to its value before the call. In a host
    /// split protocol only `init` does this itself. `finish` does not take the account state, so a
    /// failed device step or `finish` leaves `pending_state` set unless the caller wraps everything
    /// from `init` to `finish` in this method, which needs a synchronous device step. Otherwise the
    /// caller saves `pending_state` before `init` and restores it on failure. The protocols have no
    /// abort method.
    pub fn rollback_pending_state_on_error<T, E>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        let pending_state = self.pending_state.clone();
        let result = f(self);
        if result.is_err() {
            self.pending_state = pending_state;
        }
        result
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

/// Fee account registration proof to initialize an account for an fee payment asset.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct FeeAccountRegistrationProof<T: DartLimits = ()> {
    pub account: AccountPublicKey,
    pub asset_id: AssetId,
    pub amount: Balance,
    pub counter: NullifierSkGenCounter,
    pub account_state_commitment: FeeAccountStateCommitment,

    pub(crate) inner: BoundedCanonical<bp_fee_account::RegTxnProof<PallasA>, T::MaxInnerProofSize>,
}

impl<T: DartLimits> FeeAccountRegistrationProof<T> {
    /// Generate a new account state for an asset and a registration proof for it.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        key: &AccountKeyPair,
        asset_id: AssetId,
        balance: Balance,
        counter: NullifierSkGenCounter,
        identity: &[u8],
    ) -> Result<(Self, FeeAccountAssetState), Error> {
        let (account_state, rho_randomness) =
            FeeAccountAssetState::new(rng, &key.public, asset_id, balance, counter)?;
        let proof =
            Self::new_given_state(rng, key, &account_state, rho_randomness, counter, identity)?;
        Ok((proof, account_state))
    }

    /// Registration proof for `account_state` with `rho_randomness` and `counter`, e.g. from
    /// `AccountKeyPair::fee_account_state`.
    pub fn new_given_state<R: RngCore + CryptoRng>(
        rng: &mut R,
        key: &AccountKeyPair,
        account_state: &FeeAccountAssetState,
        rho_randomness: PallasScalar,
        counter: NullifierSkGenCounter,
        identity: &[u8],
    ) -> Result<Self, Error> {
        let (protocol, device_request) = FeeRegHostProtocol::init(
            rng,
            &key.public,
            account_state,
            rho_randomness,
            counter,
            identity,
        )?;

        let device_response = create_fee_account_registration_auth_proof_given_randomness(
            rng,
            &key.into(),
            account_state.current_state.initial_randomness.decode()?,
            rho_randomness,
            &device_request,
            &DeviceGenerators::from_dart_gens()?,
        )?;

        protocol.finish(rng, &device_response)
    }

    /// Verifies the fee account registration proof against the provided public key, asset ID, counter and account state commitment.
    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        identity: &[u8],
        rng: &mut R,
    ) -> Result<(), Error> {
        let proof = self.inner.decode()?;
        let tree_params = FeeAccountTreeConfig::parameters();
        RandomizedMultCheckerGuard::new_using_rng(rng).with_err(Error::RMCVerifyError, |rmc| {
            proof.verify_split(
                rng,
                &self.account.get_affine()?,
                self.amount,
                self.asset_id,
                self.counter,
                &self.account_state_commitment.as_commitment()?,
                identity,
                dart_gens().account_comm_key(),
                tree_params.even_parameters.pc_gens(),
                tree_params.even_parameters.bp_gens(),
                &poseidon_params().params,
                Some(rmc),
            )?;
            Ok(())
        })?;
        Ok(())
    }

    /// Verify this registration proof inside a batch of proofs.
    pub(crate) fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        identity: &[u8],
        rng: &mut R,
        rmc: &mut RandomizedMultChecker<PallasA>,
    ) -> Result<VerificationTuple<PallasA>, Error> {
        let proof = self.inner.decode()?;
        let tree_params = FeeAccountTreeConfig::parameters();
        Ok(proof.verify_split_and_return_tuples(
            rng,
            &self.account.get_affine()?,
            self.amount,
            self.asset_id,
            self.counter,
            &self.account_state_commitment.as_commitment()?,
            identity,
            dart_gens().account_comm_key(),
            tree_params.even_parameters.pc_gens(),
            tree_params.even_parameters.bp_gens(),
            &poseidon_params().params,
            Some(rmc),
        )?)
    }
}

impl<T: DartLimits> FeeAccountStateUpdate for FeeAccountRegistrationProof<T> {
    fn account_state_commitment(&self) -> FeeAccountStateCommitment {
        self.account_state_commitment
    }

    fn update_action(&self) -> FeeAccountStateUpdateAction {
        FeeAccountStateUpdateAction::FeeAccountRegistration {
            account: self.account,
            asset_id: self.asset_id,
            amount: self.amount,
        }
    }
}

/// A batch of Fee account registration proofs.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct BatchedFeeAccountRegistrationProof<T: DartLimits = ()> {
    pub proofs: BoundedVec<FeeAccountRegistrationProof<T>, T::MaxFeeAccountRegProofs>,
}

impl<T: DartLimits> BatchedFeeAccountRegistrationProof<T> {
    /// Generate a new batched fee account registration proof.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        registrations: &[(&AccountKeyPair, AssetId, Balance, NullifierSkGenCounter)],
        identity: &[u8],
    ) -> Result<(Self, Vec<FeeAccountAssetState>), Error> {
        let proof_rngs = reseed_rngs(rng, registrations.len());

        #[cfg(feature = "parallel")]
        let registrations = registrations.par_iter().zip(proof_rngs);
        #[cfg(not(feature = "parallel"))]
        let registrations = registrations.iter().zip(proof_rngs);

        let (proofs, states): (Vec<_>, Vec<_>) = registrations
            .map(|((account, asset_id, balance, counter), mut rng)| {
                FeeAccountRegistrationProof::new(
                    &mut rng, account, *asset_id, *balance, *counter, identity,
                )
            })
            .collect::<Result<Vec<_>, Error>>()?
            .into_iter()
            .unzip();

        let proofs = proofs.try_into().map_err(|_| Error::TooManyBatchedProofs)?;
        Ok((Self { proofs }, states))
    }

    /// Verify the batched fee account registration proofs.
    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        identity: &[u8],
        rng: &mut R,
    ) -> Result<(), Error> {
        if self.proofs.len() < 2 {
            return self
                .proofs
                .iter()
                .try_for_each(|proof| proof.verify(identity, rng));
        }

        #[cfg(feature = "parallel")]
        let tuples = self
            .proofs
            .par_iter()
            .zip(reseed_rngs(rng, self.proofs.len()))
            .map(|(proof, mut proof_rng)| {
                let guard = RandomizedMultCheckerGuard::new_using_rng(&mut proof_rng);
                guard.with_err(Error::RMCVerifyError, |rmc| {
                    proof.batched_verify(identity, &mut proof_rng, rmc)
                })
            })
            .collect::<Result<Vec<_>, Error>>()?;

        #[cfg(not(feature = "parallel"))]
        let tuples = {
            let guard = RandomizedMultCheckerGuard::new_using_rng(rng);
            guard.with_err(Error::RMCVerifyError, |rmc| {
                self.proofs
                    .iter()
                    .map(|proof| proof.batched_verify(identity, rng, rmc))
                    .collect::<Result<Vec<_>, Error>>()
            })?
        };

        let tree_params = FeeAccountTreeConfig::parameters();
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

    /// Get the total amount of all proofs in the batch.
    pub fn total_amount(&self, asset_id: AssetId) -> Balance {
        let mut total: Balance = 0;
        for proof in &self.proofs {
            if proof.asset_id == asset_id {
                total = total.saturating_add(proof.amount);
            }
        }
        total
    }
}

type BPFeeAccountTopupTxnProof<C> = bp_fee_account::FeeAccountTopupTxnProof<
    FEE_ACCOUNT_TREE_L,
    <C as CurveTreeConfig>::F0,
    <C as CurveTreeConfig>::F1,
    <C as CurveTreeConfig>::P0,
    <C as CurveTreeConfig>::P1,
>;

/// Fee payment account topup proof.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T, C))]
pub struct FeeAccountTopupProof<T: DartLimits = (), C: CurveTreeConfig = FeeAccountTreeConfig> {
    pub account: AccountPublicKey,
    pub asset_id: AssetId,
    pub amount: Balance,
    pub updated_account_state_commitment: FeeAccountStateCommitment,
    pub nullifier: FeeAccountStateNullifier,

    pub(crate) inner: BoundedCanonical<BPFeeAccountTopupTxnProof<C>, T::MaxInnerProofSize>,
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> FeeAccountTopupProof<T, C>
{
    /// Generate a new topup proof for the given state change.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        key: &AccountKeyPair,
        account_state: &mut FeeAccountAssetState,
        amount: Balance,
        ctx: &[u8],
        tree_lookup: &impl CurveTreeLookup<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<Self, Error> {
        account_state.rollback_pending_state_on_error(|account_state| {
            let (protocol, device_request) = FeeTopupHostProtocol::<C>::init(
                rng,
                &key.public,
                account_state,
                amount,
                ctx,
                tree_lookup,
            )?;

            let device_response = create_fee_account_auth_proof(
                rng,
                &key.into(),
                &device_request,
                &DeviceGenerators::from_dart_gens()?,
            )?;

            let proof = protocol.finish(rng, &device_response, tree_lookup.params())?;

            Ok(proof)
        })
    }

    /// Verifies the topup proof against the provided public key, asset ID, amount, and account state commitment.
    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
        ctx: &[u8],
        root: &Root<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C::P0, C::P1>,
    ) -> Result<(), Error> {
        PairRandomizedMultCheckerGuard::new_using_rng(rng).with(
            |even_rmc, odd_rmc| -> Result<(), Error> {
                let proof = self.inner.decode()?;
                proof.verify_split(
                    self.account.get_affine()?,
                    self.asset_id,
                    self.amount,
                    self.updated_account_state_commitment.as_commitment()?,
                    self.nullifier.get_affine()?,
                    &root,
                    ctx,
                    C::parameters(),
                    dart_gens().account_comm_key(),
                    rng,
                    Some((even_rmc, odd_rmc)),
                )?;
                Ok(())
            },
        )?;

        Ok(())
    }

    /// Verify this fee account topup proof inside a batch of proofs.
    pub(crate) fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
        ctx: &[u8],
        root: &Root<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C::P0, C::P1>,
        rmc: Option<&mut RandomizedMultChecker<PallasA>>,
    ) -> Result<
        (
            VerificationTuple<Affine<C::P0>>,
            VerificationTuple<Affine<C::P1>>,
        ),
        Error,
    > {
        let proof = self.inner.decode()?;
        let tuples = proof.verify_split_and_return_tuples(
            self.account.get_affine()?,
            self.asset_id,
            self.amount,
            self.updated_account_state_commitment.as_commitment()?,
            self.nullifier.get_affine()?,
            &root,
            ctx,
            C::parameters(),
            dart_gens().account_comm_key(),
            rng,
            rmc,
        )?;
        Ok(tuples)
    }
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> FeeAccountStateUpdate for FeeAccountTopupProof<T, C>
{
    fn account_state_commitment(&self) -> FeeAccountStateCommitment {
        self.updated_account_state_commitment
    }

    fn update_action(&self) -> FeeAccountStateUpdateAction {
        FeeAccountStateUpdateAction::FeeAccountTopup {
            account: self.account,
            asset_id: self.asset_id,
            amount: self.amount,
            nullifier: self.nullifier,
        }
    }
}

/// A batch of Fee account topup proofs.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T, C))]
pub struct BatchedFeeAccountTopupProof<
    T: DartLimits = (),
    C: CurveTreeConfig = FeeAccountTreeConfig,
> {
    pub root_block: BlockNumber,

    pub proofs: BoundedVec<FeeAccountTopupProof<T, C>, T::MaxFeeAccountTopupProofs>,
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> BatchedFeeAccountTopupProof<T, C>
{
    /// Generate a new batched fee account topups proof.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        topups: &mut [(&AccountKeyPair, Balance, FeeAccountAssetState)],
        ctx: &[u8],
        tree_lookup: impl CurveTreeLookup<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C> + MaybeSendSync,
    ) -> Result<Self, Error> {
        Self::rollback_pending_states_on_error(topups, |topups| {
            let root_block = tree_lookup.get_block_number()?;
            let proof_rngs = reseed_rngs(rng, topups.len());

            #[cfg(feature = "parallel")]
            let topups = topups.par_iter_mut().zip(proof_rngs);
            #[cfg(not(feature = "parallel"))]
            let topups = topups.iter_mut().zip(proof_rngs);

            let proofs = topups
                .map(|((key, amount, account_state), mut rng)| {
                    FeeAccountTopupProof::new(
                        &mut rng,
                        key,
                        account_state,
                        *amount,
                        ctx,
                        &tree_lookup,
                    )
                })
                .collect::<Result<Vec<_>, Error>>()?;

            Ok(Self {
                root_block: try_block_number(root_block)?,
                proofs: proofs.try_into().map_err(|_| Error::TooManyBatchedProofs)?,
            })
        })
    }

    /// Verify the batched fee account topup proofs.
    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
        ctx: &[u8],
        tree_roots: &impl ValidateCurveTreeRoot<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<(), Error> {
        // Get the curve tree root.
        let root = tree_roots
            .get_block_root(self.root_block.into())
            .ok_or_else(|| {
                log::error!("Invalid root for fee account topup proof");
                Error::CurveTreeRootNotFound
            })?;
        let root = root.root_node()?;
        let proof_rngs = reseed_rngs(rng, self.proofs.len());

        #[cfg(feature = "parallel")]
        let proofs = self.proofs.par_iter().zip(proof_rngs);
        #[cfg(not(feature = "parallel"))]
        let proofs = self.proofs.iter().zip(proof_rngs);

        // NOTE: This could single pair of RMC if allowed to pass the pair in proof.verify
        proofs
            .map(|(proof, mut proof_rng)| proof.verify(&mut proof_rng, ctx, &root))
            .collect()
    }

    /// Verify the batched fee account topup proofs.
    pub fn batched_verify<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
        ctx: &[u8],
        tree_roots: &impl ValidateCurveTreeRoot<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<(), Error> {
        let batch_size = self.proofs.len();
        if batch_size < 2 {
            return self.verify(rng, ctx, tree_roots);
        }

        // Get the curve tree root.
        let root = tree_roots
            .get_block_root(self.root_block.into())
            .ok_or_else(|| {
                log::error!("Invalid root for fee account topup proof");
                Error::CurveTreeRootNotFound
            })?;
        let root = root.root_node()?;

        #[cfg(feature = "parallel")]
        let tuples = self
            .proofs
            .par_iter()
            .zip(reseed_rngs(rng, batch_size))
            .map(|(proof, mut proof_rng)| {
                let guard = RandomizedMultCheckerGuard::new_using_rng(&mut proof_rng);
                guard.with_err(Error::RMCVerifyError, |rmc| {
                    proof.batched_verify(&mut proof_rng, ctx, &root, Some(rmc))
                })
            })
            .collect::<Result<Vec<_>, Error>>()?;

        #[cfg(not(feature = "parallel"))]
        let tuples = {
            let guard = RandomizedMultCheckerGuard::new_using_rng(rng);
            guard.with_err(Error::RMCVerifyError, |rmc| {
                self.proofs
                    .iter()
                    .map(|proof| proof.batched_verify(rng, ctx, &root, Some(rmc)))
                    .collect::<Result<Vec<_>, Error>>()
            })?
        };

        let (even_tuples, odd_tuples): (Vec<_>, Vec<_>) = tuples.into_iter().unzip();

        let params = C::parameters();
        batch_verify_bp_with_rng(
            even_tuples,
            odd_tuples,
            params.even_parameters.pc_gens(),
            params.odd_parameters.pc_gens(),
            params.even_parameters.bp_gens(),
            params.odd_parameters.bp_gens(),
            rng,
        )?;

        Ok(())
    }

    /// Get the number of proofs in the batch.
    pub fn len(&self) -> usize {
        self.proofs.len()
    }

    /// Get the total amount of all proofs in the batch.
    pub fn total_amount(&self, asset_id: AssetId) -> Balance {
        let mut total: Balance = 0;
        for proof in &self.proofs {
            if proof.asset_id == asset_id {
                total = total.saturating_add(proof.amount);
            }
        }
        total
    }

    /// Runs `f` and, if it errors, restores the `pending_state` of every state in `topups` to its
    /// value before the call.
    fn rollback_pending_states_on_error<U>(
        topups: &mut [(&AccountKeyPair, Balance, FeeAccountAssetState)],
        f: impl FnOnce(&mut [(&AccountKeyPair, Balance, FeeAccountAssetState)]) -> Result<U, Error>,
    ) -> Result<U, Error> {
        let pending_states = topups
            .iter()
            .map(|(_, _, state)| state.pending_state.clone())
            .collect::<Vec<_>>();
        let result = f(topups);
        if result.is_err() {
            for ((_, _, state), pending_state) in topups.iter_mut().zip(pending_states) {
                state.pending_state = pending_state;
            }
        }
        result
    }
}

#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T, C))]
pub struct FeeAccountPaymentProof<T: DartLimits = (), C: CurveTreeConfig = FeeAccountTreeConfig> {
    pub asset_id: AssetId,
    pub amount: Balance,
    pub root_block: BlockNumber,
    pub updated_account_state_commitment: FeeAccountStateCommitment,
    pub nullifier: FeeAccountStateNullifier,

    pub(crate) inner: BoundedCanonical<BPFeePaymentSplitProof<C>, T::MaxInnerProofSize>,
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> FeeAccountPaymentProof<T, C>
{
    /// Estimates the SCALE-encoded byte length of a payment proof for a positive tree height.
    ///
    /// Includes the public fields, compact length prefixes, divisor commitments, and both
    /// Bulletproofs. Uses the tree gadget's multiplication-gate estimate, so the result can
    /// differ from the actual size at inner-product round boundaries. This is not a bound
    /// for validating untrusted proofs and does not check tree capacity or `DartLimits`.
    ///
    /// # Panics
    /// Panics if `tree_height` is zero.
    pub fn estimate_encoded_size(tree_height: u8) -> usize {
        use ark_dlog_gadget::dlog::DiscreteLogParameters;
        use curve_tree_relations::prover::{get_chunk_lengths, tree_mult_gate_estimate};

        assert!(tree_height > 0, "fee account tree height must be positive");
        let height = usize::from(tree_height);
        let even_levels = height / 2;
        let odd_levels = height.div_ceil(2);
        let even_gates = tree_mult_gate_estimate(even_levels, FEE_ACCOUNT_TREE_L, 1);
        let odd_gates = tree_mult_gate_estimate(odd_levels, FEE_ACCOUNT_TREE_L, 1);
        let (even_chunk_len, odd_chunk_len) =
            get_chunk_lengths::<C::DLogParams0, C::DLogParams1>(None, (even_gates, odd_gates));

        // 2 * C::DLogParams0::decomposition_size() because it contains the scalar decomposition and
        // divisor coefficients.
        let even_chunks = 2 * C::DLogParams0::decomposition_size() / even_chunk_len;
        let odd_chunks = 2 * C::DLogParams1::decomposition_size() / odd_chunk_len;

        let compact_len = |length: usize| codec::Compact(length as u64).encoded_size();
        let point_size = ARK_EC_BASE_FIELD_SIZE;

        let path_size =
            // 2 `Compact` per level. Each `Compact` is for length of a vector; vectors at each level
            // being for randomized nodes and divisor commitments.
            2 * (compact_len(even_levels) + compact_len(odd_levels))
            + height * point_size // 1 point per randomized node
                // For divisor commitments at each level.
            + even_levels * (compact_len(even_chunks) + even_chunks * point_size)
            + odd_levels * (compact_len(odd_chunks) + odd_chunks * point_size);

        let r1cs_size =
            |levels: usize, chunks: usize, chunk_len: usize, gates: usize, root: bool| {
                let non_root_levels = levels - usize::from(root);
                // Only non-root levels have divisor coefficients and hence commitments.
                let vector_commitments = levels * chunks + non_root_levels;
                let coefficient_commitments = 3 * vector_commitments + 5;
                let dimension = gates.max(if levels > 0 { chunk_len } else { 1 });
                let rounds = dimension.next_power_of_two().ilog2() as usize;
                // Points and scalars each R1CS proof contains like commitment to input, output wires,
                // blinding, the evaluation of combined polynomial, etc
                let fixed_points_and_scalars = 8 * point_size;
                fixed_points_and_scalars
                    + 1         // Option for second phase of R1CS
                    + compact_len(coefficient_commitments)
                    + coefficient_commitments * point_size
                    + 2 * (compact_len(rounds) + rounds * point_size)
            };
        let even_proof_size = r1cs_size(
            even_levels,
            even_chunks,
            even_chunk_len,
            even_gates + usize::from(FEE_BALANCE_BITS),
            height % 2 == 0,
        );
        let odd_proof_size = r1cs_size(
            odd_levels,
            odd_chunks,
            odd_chunk_len,
            odd_gates,
            height % 2 != 0,
        );
        // Includes the payment sigma proofs (nullifier, BP balance, BP randomness relations),
        // the account commitment proofs and the new-commitment anchor proofs. Calibrated to the
        // encoded size of the current proof.
        let fixed_sigma_proofs_size = 1032;
        let inner_size = path_size + even_proof_size + odd_proof_size + fixed_sigma_proofs_size + 1;
        let public_fields_size = AssetId::max_encoded_len()
            + Balance::max_encoded_len()
            + BlockNumber::max_encoded_len()
            + FeeAccountStateCommitment::max_encoded_len()
            + FeeAccountStateNullifier::max_encoded_len();
        public_fields_size + compact_len(inner_size) + inner_size
    }

    /// Generate a new payment proof for the given fee payment account.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        key: &AccountKeyPair,
        ctx: &[u8],
        account_state: &mut FeeAccountAssetState,
        amount: Balance,
        tree_lookup: impl CurveTreeLookup<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<Self, Error> {
        account_state.rollback_pending_state_on_error(|account_state| {
            let root_block = tree_lookup.get_block_number()?;

            let (protocol, device_request) =
                FeePaymentHostProtocol::<C>::init(rng, account_state, amount, ctx, &tree_lookup)?;

            let tree_params = tree_lookup.params();
            let device_response = create_fee_payment_auth_proof(
                rng,
                &key.into(),
                &device_request,
                &DeviceGenerators::from_host_given_pc_gens(
                    tree_params.even_parameters.sl_params.pc_gens(),
                ),
            )?;

            let proof = protocol.finish(rng, &device_response, root_block, tree_params)?;
            Ok(proof)
        })
    }

    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
        ctx: &[u8],
        tree_roots: impl ValidateCurveTreeRoot<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<(), Error> {
        PairRandomizedMultCheckerGuard::new_using_rng(rng).with(
            |even_rmc, odd_rmc| -> Result<(), Error> {
                let root = tree_roots
                    .get_block_root(self.root_block.into())
                    .ok_or(Error::CurveTreeRootNotFound)?;
                let root = root.root_node()?;
                let proof = self.inner.decode()?;
                let account_comm_key = dart_gens().account_comm_key();
                let updated_account_commitment =
                    self.updated_account_state_commitment.as_commitment()?;
                let nullifier = self.nullifier.get_affine()?;

                // Phase 1: derive challenge_h from host transcript
                let (mut even_verifier, odd_verifier, challenge_h, comm_old, comm_new) =
                    proof.challenge_contribution::<C::DLogParams0, C::DLogParams1>(
                        self.asset_id,
                        self.amount,
                        updated_account_commitment,
                        nullifier,
                        &root,
                        ctx,
                        tree_roots.params(),
                        account_comm_key.clone(),
                    )?;

                // Phase 2: reconstruct ledger_nonce and verify auth proof
                let challenge_h_bytes = serialize_challenge(&challenge_h)?;
                let ledger_nonce: Vec<u8> = challenge_h_bytes
                    .iter()
                    .chain(ctx.iter())
                    .copied()
                    .collect();

                let sk_gen = account_comm_key.sk_gen();
                let pc_gens = tree_roots.params().even_parameters.sl_params.pc_gens();
                let (b_blinding, anchor_gen) = (pc_gens.B_blinding, pc_gens.B);

                let rerandomized_leaf = proof.partial.rerandomized_leaf()?;
                proof.commitment_proof.auth_proof.verify(
                    &rerandomized_leaf,
                    &updated_account_commitment.0,
                    nullifier,
                    &ledger_nonce,
                    &polymesh_dart_bp::auth_proofs::DeviceTxnType::FeePayment {
                        asset_id: self.asset_id,
                        amount: self.amount,
                    },
                    sk_gen,
                    b_blinding,
                    anchor_gen,
                    Some(even_rmc),
                )?;

                // Phase 3: hash auth_proof into transcript, derive final challenge, verify host
                let mut auth_proof_bytes = Vec::new();
                proof
                    .commitment_proof
                    .auth_proof
                    .serialize_compressed(&mut auth_proof_bytes)?;
                even_verifier
                    .transcript()
                    .append_message(AUTH_PROOF_LABEL, &auth_proof_bytes);
                let challenge_h_final = even_verifier
                    .transcript()
                    .challenge_scalar::<PallasScalar>(TXN_CHALLENGE_LABEL);

                let (even_tuple, odd_tuple) =
                proof.verify_host_and_return_tuples_with_given_challenge::<
                    _,
                    C::DLogParams0,
                    C::DLogParams1,
                >(
                    &challenge_h_final,
                    even_verifier,
                    odd_verifier,
                    self.asset_id,
                    self.amount,
                    updated_account_commitment,
                    nullifier,
                    tree_roots.params(),
                    account_comm_key,
                    rng,
                    Some(even_rmc),
                    Some((comm_old, comm_new)),
                )?;

                polymesh_dart_bp::util::handle_verification_tuples(
                    even_tuple,
                    odd_tuple,
                    tree_roots.params(),
                    Some((even_rmc, odd_rmc)),
                )?;

                Ok(())
            },
        )?;

        Ok(())
    }
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> FeeAccountStateUpdate for FeeAccountPaymentProof<T, C>
{
    fn account_state_commitment(&self) -> FeeAccountStateCommitment {
        self.updated_account_state_commitment
    }

    fn update_action(&self) -> FeeAccountStateUpdateAction {
        FeeAccountStateUpdateAction::FeePayment {
            asset_id: self.asset_id,
            amount: self.amount,
            nullifier: self.nullifier,
        }
    }
}

/// Fee payment + batch of proofs.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T, C))]
pub struct FeePaymentWithBatchedProofs<
    T: DartLimits = (),
    C: CurveTreeConfig = FeeAccountTreeConfig,
> {
    /// The fee payment associated with this batch of proofs.
    pub fee_payment: FeeAccountPaymentProof<T, C>,
    /// The batched proofs associated with this fee payment.
    pub batched_proofs: BatchedProofs<T>,
    /// Indicates whether anyone can submit this batch of proofs and receive the associated fee.
    pub is_broadcast: bool,
}

pub const FEE_PAYMENT_BATCH_CTX: &[u8] = b"FeePaymentBatch";
pub const FEE_PAYMENT_BATCH_BROADCAST_CTX: &[u8] = b"FeePaymentBatchBroadcast";

#[cfg(test)]
mod tests {
    use super::*;
    use crate::curve_tree::ProverCurveTree;
    use rand_core::SeedableRng;

    #[test]
    fn batch_proof_context_encoding() {
        let nullifier =
            FeeAccountStateNullifier(CompressedAffine::from_str(&"07".repeat(32)).unwrap());
        assert_eq!(
            hex::encode(relayer_batch_proof_context(&nullifier)),
            "6c706f6c796d6573682f646172742f7375626d697373696f6e2f7631010707070707070707070707070707070707070707070707070707070707070707"
        );
        assert_eq!(
            hex::encode(non_relayer_batch_proof_context(&[9u8; 32])),
            "6c706f6c796d6573682f646172742f7375626d697373696f6e2f7631020909090909090909090909090909090909090909090909090909090909090909"
        );
    }

    #[test]
    fn fee_payment_encoded_size_by_tree_height() {
        let mut rng = rand_chacha::ChaCha20Rng::from_seed([42; 32]);
        let keys = AccountKeys::rand(&mut rng).unwrap();
        let ctx = b"fee-payment-size";

        for height in 1..=10 {
            let mut tree = ProverCurveTree::<
                FEE_ACCOUNT_TREE_L,
                FEE_ACCOUNT_TREE_M,
                FeeAccountTreeConfig,
            >::new(height)
            .unwrap();
            let (mut state, _) =
                FeeAccountAssetState::new(&mut rng, &keys.acct.public, 0, 1000, 0).unwrap();
            let leaf = state.current_commitment().unwrap().as_leaf_value().unwrap();
            tree.insert(leaf).unwrap();
            tree.store_root().unwrap();
            let witness_path = tree.get_path_to_leaf(leaf).unwrap();
            assert_eq!(
                witness_path.even_internal_nodes.len() + witness_path.odd_internal_nodes.len(),
                usize::from(height),
                "fee account leaf witness path at height {height}",
            );

            let proof = FeeAccountPaymentProof::<()>::new(
                &mut rng, &keys.acct, ctx, &mut state, 200, &tree,
            )
            .unwrap();
            proof.verify(&mut rng, ctx, &tree.root().unwrap()).unwrap();
            let actual_size = proof.encode().len();
            let estimated_size = FeeAccountPaymentProof::<()>::estimate_encoded_size(height);
            println!(
                "fee payment height {height}: {actual_size} SCALE bytes, estimate {estimated_size}",
            );
            assert!(
                estimated_size >= actual_size && estimated_size - actual_size <= 128,
                "height {height}: actual {actual_size}, estimate {estimated_size}",
            );
            let inner = proof.inner.decode().unwrap();
            let path = &inner.partial.re_randomized_path;
            assert_eq!(
                path.path.even_commitments.len() + path.path.odd_commitments.len(),
                usize::from(height),
                "fee account leaf proof path at height {height}",
            );
        }
    }

    #[test]
    fn fee_account_state_derived_from_key() {
        let mut rng = rand_chacha::ChaCha20Rng::from_seed([7; 32]);
        let keys = AccountKeys::rand(&mut rng).unwrap();
        let ctx = b"fee-derived-state";
        let (asset_id, balance, counter) = (FEE_ASSET_ID, 1000, 0);

        let (state, rho_randomness) = keys
            .acct
            .fee_account_state(asset_id, balance, counter, ctx)
            .unwrap();
        let (again, _) = keys
            .acct
            .fee_account_state(asset_id, balance, counter, ctx)
            .unwrap();
        assert_eq!(state.current_state, again.current_state);

        let (initial_randomness, derived_rho_randomness) = keys
            .acct
            .derive_fee_account_randomness(ctx, asset_id, counter)
            .unwrap();
        assert_eq!(rho_randomness, derived_rho_randomness);
        assert_eq!(
            state.current_state.initial_rho.decode().unwrap(),
            bp_fee_account::fee_initial_rho(
                &keys.acct.public.get_affine().unwrap(),
                asset_id,
                counter,
                rho_randomness,
                &poseidon_params().params,
            )
            .unwrap()
        );
        assert_eq!(
            state.current_state.initial_randomness.decode().unwrap(),
            initial_randomness
        );

        // Same input as a regular account yields unrelated values.
        let (randomness, account_rho_randomness) = keys
            .acct
            .derive_account_randomness(ctx, asset_id, counter)
            .unwrap();
        assert_ne!(initial_randomness, randomness);
        assert_ne!(rho_randomness, account_rho_randomness);

        let (next, _) = keys
            .acct
            .fee_account_state(asset_id, balance, counter + 1, ctx)
            .unwrap();
        assert_ne!(state.current_state, next.current_state);

        let proof = FeeAccountRegistrationProof::<()>::new_given_state(
            &mut rng,
            &keys.acct,
            &state,
            rho_randomness,
            counter,
            ctx,
        )
        .unwrap();
        assert_eq!(
            proof.account_state_commitment,
            state.current_commitment().unwrap()
        );
        proof.verify(ctx, &mut rng).unwrap();

        // The counter is part of the statement
        let mut wrong_counter = proof.clone();
        wrong_counter.counter += 1;
        assert!(wrong_counter.verify(ctx, &mut rng).is_err());

        // A state for one counter does not register under another
        assert!(
            FeeAccountRegistrationProof::<()>::new_given_state(
                &mut rng,
                &keys.acct,
                &state,
                rho_randomness,
                counter + 1,
                ctx,
            )
            .is_err()
        );
    }
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> FeePaymentWithBatchedProofs<T, C>
{
    /// Generate a new fee payment for a batch of proofs.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        key: &AccountKeyPair,
        batched_proofs: BatchedProofs<T>,
        account_state: &mut FeeAccountAssetState,
        identity: Option<&[u8]>,
        amount: Balance,
        tree_lookup: impl CurveTreeLookup<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<Self, Error> {
        account_state.rollback_pending_state_on_error(|account_state| {
            let label = if identity.is_none() {
                FEE_PAYMENT_BATCH_BROADCAST_CTX
            } else {
                FEE_PAYMENT_BATCH_CTX
            };
            let ctx = batched_proofs.ctx(label, identity);
            let fee_payment =
                FeeAccountPaymentProof::new(rng, key, &ctx.0, account_state, amount, tree_lookup)?;

            Ok(Self {
                fee_payment,
                batched_proofs,
                is_broadcast: identity.is_none(),
            })
        })
    }

    /// Verifies only the fee payment for this batch of proofs.
    pub fn verify_fee_payment<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
        identity: Option<&[u8]>,
        tree_roots: impl ValidateCurveTreeRoot<FEE_ACCOUNT_TREE_L, FEE_ACCOUNT_TREE_M, C>,
    ) -> Result<(), Error> {
        if self.is_broadcast != identity.is_none() {
            return Err(Error::CryptoError(
                "is_broadcast does not match identity presence".to_string(),
            ));
        }
        let ctx = self.fee_payment_ctx(identity);
        self.fee_payment.verify(rng, &ctx.0, tree_roots)
    }

    /// Get the fee payment ctx for this batch of proofs.
    pub fn fee_payment_ctx(&self, identity: Option<&[u8]>) -> ProofHash {
        let label = if identity.is_none() {
            FEE_PAYMENT_BATCH_BROADCAST_CTX
        } else {
            FEE_PAYMENT_BATCH_CTX
        };
        self.batched_proofs.ctx(label, identity)
    }
}
