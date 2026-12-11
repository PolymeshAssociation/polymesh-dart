use crate::Error;
use crate::auth_proofs::account_comm_key::AccountCommitmentKeyTrait;
use crate::auth_proofs::keys::FEE_RHO_CONTEXT_DST;
use crate::auth_proofs::{AUTH_TXN_LABEL, DeviceTxnType, NULLIFIER_LABEL};
use crate::poseidon_impls::poseidon_2::{Poseidon_hash_2_simple, Poseidon2Params};
use crate::{
    ACCOUNT_COMMITMENT_LABEL, NONCE_LABEL, RE_RANDOMIZED_PATH_LABEL, TXN_CHALLENGE_LABEL,
    add_to_transcript, dst, error::Result,
};
use ark_ec::AffineRepr;
use ark_ec::{CurveGroup, VariableBaseMSM};
use ark_ff::Field;
use ark_ff::field_hashers::{DefaultFieldHasher, HashToField};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::UniformRand;
use ark_std::string::ToString;
use ark_std::vec::Vec;
use dock_crypto_utils::randomized_mult_checker::RandomizedMultChecker;
use dock_crypto_utils::transcript::{MerlinTranscript, Transcript};
use polymesh_dart_common::{AssetId, Balance, MAX_FEE_BALANCE, NullifierSkGenCounter};
use rand_core::CryptoRngCore;
use schnorr_pok::discrete_log::{
    PokDiscreteLogProtocol, PokPedersenCommitment, PokPedersenCommitmentProtocol,
};
use schnorr_pok::partial::{Partial2PokPedersenCommitment, PartialPokDiscreteLog};
use sha2::Sha256;
use zeroize::{Zeroize, ZeroizeOnDrop};

// For new fee account commitment, auth proof will prove
// comm_new_1 = G_{Aff} * sk + B * r'
// Host will prove
// comm_new_2 = ... + G_i * rho + G_j * s + B * r'', with r'' = -r'
// And verifier will check if comm_new_1 + comm_new_2 == comm_new (the final fee account commitment being inserted into tree).
// The auth proof publishes R = anchor_gen * r' and proves it with the response for r'. The host proves
// -R = anchor_gen * r'' with the response for r'', which forces r'' = -r'.
//
// For old fee account commitment, auth proof will prove
// comm_new_3 = G_{Aff} * sk + B * r'
// Host will prove
// comm_new_4 = ... + G_i * rho + G_j * s + B * r'', such r = r' + r'' where B * r is the blinding used to hide the actual old fee account commitment
// And verifier will check if comm_new_3 + comm_new_4 == comm_old (the re-randomized old fee account commitment whose membership is being proven)

/// For fee account related transactions
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct AuthProofFeePayment<G: AffineRepr> {
    /// The state (commitment) being invalidated through nullifier
    /// For Pedersen commitment to secret key and part of randomness used to re-randomize the commitment
    pub proof_re_randomized_account_commitment: PokPedersenCommitment<G>,
    /// The new state (commitment) being created
    /// For Pedersen commitment to secret key and the device's blinding of the new commitment
    pub proof_updated_account_commitment: Partial2PokPedersenCommitment<G>,
    /// `pk + comm_re_rand_gen * rand_1_old_comm`
    pub partial_re_randomized_account_commitment: G,
    /// `pk + comm_re_rand_gen * rand_1_new_comm`
    pub partial_updated_account_commitment: G,
    /// `anchor_gen * rand_1_new_comm`
    pub rand_new_comm_anchor: G,
    /// Proof of `rand_new_comm_anchor`, sharing the response for `rand_1_new_comm` with `proof_updated_account_commitment`
    pub resp_rand_new_comm_anchor: PartialPokDiscreteLog<G>,
}

impl<G: AffineRepr> AuthProofFeePayment<G> {
    pub fn new<R: CryptoRngCore>(
        rng: &mut R,
        sk: G::ScalarField,
        rand_1_old_comm: G::ScalarField, // part of commitment randomness used to re-randomize the old state commitment
        rand_1_new_comm: G::ScalarField, // device's blinding of the new state commitment
        re_randomized_account_commitment: &G,
        updated_account_commitment: &G,
        nullifier: G,
        nonce: &[u8], // This could be the same nonce used by host device or a concatenation of host's nonce and other data like its challenge (if doing sequential)
        txn_type: &DeviceTxnType,
        sk_gen: G,
        comm_re_rand_gen: G, // generator used to re-randomize the commitment
        anchor_gen: G,       // generator for the public anchor of rand_1_new_comm
    ) -> Result<Self> {
        let mut transcript = MerlinTranscript::new(AUTH_TXN_LABEL);

        add_to_transcript!(
            transcript,
            NULLIFIER_LABEL,
            nullifier,
            NONCE_LABEL,
            nonce,
            RE_RANDOMIZED_PATH_LABEL, // TODO: Choose different label or hash the whole path
            re_randomized_account_commitment,
            ACCOUNT_COMMITMENT_LABEL,
            updated_account_commitment
        );
        txn_type.add_to_transcript(&mut transcript)?;

        let sk_blinding = G::ScalarField::rand(rng);
        let rand_new_blinding = G::ScalarField::rand(rng);

        // For old (re randomized) account commitment `G_aff * sk + B_blinding * rand_1_old_comm` where `rand_1_old_comm` is part of the blinding used in curve tree
        let proto_old = PokPedersenCommitmentProtocol::init(
            sk,
            sk_blinding,
            &sk_gen,
            rand_1_old_comm,
            G::ScalarField::rand(rng),
            &comm_re_rand_gen,
        );

        // For new account commitment `G_aff * sk + B_blinding * rand_1_new_comm`
        let proto_new = PokPedersenCommitmentProtocol::init(
            sk,
            sk_blinding,
            &sk_gen,
            rand_1_new_comm,
            rand_new_blinding,
            &comm_re_rand_gen,
        );

        // For `rand_new_comm_anchor = anchor_gen * rand_1_new_comm`
        let proto_anchor =
            PokDiscreteLogProtocol::init(rand_1_new_comm, rand_new_blinding, &anchor_gen);

        let pk = sk_gen * sk;
        let partial_re_randomized_account_commitment =
            (pk + comm_re_rand_gen * rand_1_old_comm).into_affine();
        let partial_updated_account_commitment =
            (pk + comm_re_rand_gen * rand_1_new_comm).into_affine();
        let rand_new_comm_anchor = (anchor_gen * rand_1_new_comm).into_affine();

        proto_old.challenge_contribution(
            &sk_gen,
            &comm_re_rand_gen,
            &partial_re_randomized_account_commitment,
            dst::FEE_AUTH_ACC_COMM_OLD,
            &mut transcript,
        )?;
        proto_new.challenge_contribution(
            &sk_gen,
            &comm_re_rand_gen,
            &partial_updated_account_commitment,
            dst::FEE_AUTH_ACC_COMM_NEW,
            &mut transcript,
        )?;
        proto_anchor.challenge_contribution(
            &anchor_gen,
            &rand_new_comm_anchor,
            dst::FEE_AUTH_ACC_COMM_NEW_ANCHOR,
            &mut transcript,
        )?;

        let challenge = transcript.challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        // old commitment gets the full proof (generates both sk and randomness responses)
        let proof_re_randomized_account_commitment = proto_old.gen_proof(&challenge);
        // new commitment gets the partial proof (sk response is shared from old)
        let proof_updated_account_commitment = proto_new.gen_partial2_proof(&challenge);
        // anchor response is shared from the new commitment
        let resp_rand_new_comm_anchor = proto_anchor.gen_partial_proof();

        Ok(Self {
            proof_re_randomized_account_commitment,
            proof_updated_account_commitment,
            partial_re_randomized_account_commitment,
            partial_updated_account_commitment,
            rand_new_comm_anchor,
            resp_rand_new_comm_anchor,
        })
    }

    pub fn challenge_contribution(
        &self,
        sk_gen: &G,
        comm_re_rand_gen: &G,
        anchor_gen: &G,
        transcript: &mut MerlinTranscript,
    ) -> Result<()> {
        self.proof_re_randomized_account_commitment
            .challenge_contribution(
                sk_gen,
                comm_re_rand_gen,
                &self.partial_re_randomized_account_commitment,
                dst::FEE_AUTH_ACC_COMM_OLD,
                transcript,
            )?;

        self.proof_updated_account_commitment
            .challenge_contribution(
                sk_gen,
                comm_re_rand_gen,
                &self.partial_updated_account_commitment,
                dst::FEE_AUTH_ACC_COMM_NEW,
                transcript,
            )?;

        self.resp_rand_new_comm_anchor.challenge_contribution(
            anchor_gen,
            &self.rand_new_comm_anchor,
            dst::FEE_AUTH_ACC_COMM_NEW_ANCHOR,
            transcript,
        )?;
        Ok(())
    }

    pub fn verify_given_challenge(
        &self,
        sk_gen: &G,
        comm_re_rand_gen: &G,
        anchor_gen: &G,
        challenge: &G::ScalarField,
        mut rmc: Option<&mut RandomizedMultChecker<G>>,
    ) -> Result<()> {
        verify_or_rmc_3!(
            rmc,
            self.proof_re_randomized_account_commitment,
            "Failed to verify auth proof for fee payment - old account failed",
            self.partial_re_randomized_account_commitment,
            *sk_gen,
            *comm_re_rand_gen,
            challenge,
        );

        verify_or_rmc_3!(
            rmc,
            self.proof_updated_account_commitment,
            "Failed to verify auth proof for fee payment - new account failed",
            self.partial_updated_account_commitment,
            *sk_gen,
            *comm_re_rand_gen,
            challenge,
            &self.proof_re_randomized_account_commitment.response1,
        );

        verify_or_rmc_2!(
            rmc,
            self.resp_rand_new_comm_anchor,
            "Failed to verify auth proof for fee payment - new account anchor failed",
            self.rand_new_comm_anchor,
            *anchor_gen,
            challenge,
            &self.proof_updated_account_commitment.response2,
        );

        Ok(())
    }

    pub fn verify(
        &self,
        re_randomized_account_commitment: &G,
        updated_account_commitment: &G,
        nullifier: G,
        nonce: &[u8], // This could be the same nonce used by host device or a concatenation of host's nonce and other data like its challenge (if doing sequential)
        txn_type: &DeviceTxnType,
        sk_gen: G,
        comm_re_rand_gen: G, // generator used to re-randomize the commitment
        anchor_gen: G,       // generator for the public anchor of rand_1_new_comm
        rmc: Option<&mut RandomizedMultChecker<G>>,
    ) -> Result<()> {
        let mut transcript = MerlinTranscript::new(AUTH_TXN_LABEL);

        add_to_transcript!(
            transcript,
            NULLIFIER_LABEL,
            nullifier,
            NONCE_LABEL,
            nonce,
            RE_RANDOMIZED_PATH_LABEL,
            re_randomized_account_commitment,
            ACCOUNT_COMMITMENT_LABEL,
            updated_account_commitment
        );
        txn_type.add_to_transcript(&mut transcript)?;

        self.challenge_contribution(&sk_gen, &comm_re_rand_gen, &anchor_gen, &mut transcript)?;

        let challenge = transcript.challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        self.verify_given_challenge(&sk_gen, &comm_re_rand_gen, &anchor_gen, &challenge, rmc)
    }
}

#[derive(
    Clone, PartialEq, Eq, Debug, CanonicalSerialize, CanonicalDeserialize, Zeroize, ZeroizeOnDrop,
)]
pub struct FeeAccountState<G: AffineRepr> {
    pub pk: G,
    pub balance: Balance,
    /// This is 0 for PolyX is always revealed when paying fee
    /// Including the asset-id as we might need to support multiple fee currencies in future.
    pub asset_id: AssetId,
    pub initial_rho: G::ScalarField,
    pub initial_randomness: G::ScalarField,
    pub rho: G::ScalarField,
    pub randomness: G::ScalarField,
}

#[cfg_attr(
    all(test, feature = "nightly_mocking_tests"),
    mocktopus::macros::mockable
)]
impl<G: AffineRepr> FeeAccountState<G> {
    /// Returns `(FeeAccountState, rho_randomness)` where `rho_randomness` is needed for the registration proof.
    pub fn new<R: CryptoRngCore>(
        rng: &mut R,
        pk: G,
        balance: Balance,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
    ) -> Result<(Self, G::ScalarField)> {
        let randomness = G::ScalarField::rand(rng);
        let rho_randomness = G::ScalarField::rand(rng);
        let state = Self::new_given_randomness(
            pk,
            balance,
            asset_id,
            counter,
            randomness,
            rho_randomness,
            poseidon_config,
        )?;
        Ok((state, rho_randomness))
    }

    /// Registered state with `initial_randomness = randomness` and
    /// `initial_rho = fee_initial_rho(pk, asset_id, counter, rho_randomness)`.
    pub fn new_given_randomness(
        pk: G,
        balance: Balance,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        randomness: G::ScalarField,
        rho_randomness: G::ScalarField,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
    ) -> Result<Self> {
        #[cfg(not(feature = "ignore_prover_input_sanitation"))]
        if balance > MAX_FEE_BALANCE {
            return Err(Error::AmountTooLarge(balance));
        }
        let initial_rho = fee_initial_rho(&pk, asset_id, counter, rho_randomness, poseidon_config)?;
        Ok(Self {
            pk,
            balance,
            asset_id,
            initial_rho,
            initial_randomness: randomness,
            rho: initial_rho,
            randomness,
        })
    }

    pub fn commit<CK: AccountCommitmentKeyTrait<G>>(
        &self,
        account_comm_key: &CK,
    ) -> Result<FeeAccountStateCommitment<G>> {
        let comm = self.comm_without_sk(account_comm_key)?;
        Ok(FeeAccountStateCommitment((comm + self.pk).into_affine()))
    }

    fn comm_without_sk<CK: AccountCommitmentKeyTrait<G>>(
        &self,
        account_comm_key: &CK,
    ) -> Result<G::Group> {
        let comm = G::Group::msm(
            &[
                account_comm_key.balance_gen(),
                account_comm_key.asset_id_gen(),
                account_comm_key.rho_gen(),
                account_comm_key.current_rho_gen(),
                account_comm_key.randomness_gen(),
                account_comm_key.current_randomness_gen(),
            ],
            &[
                G::ScalarField::from(self.balance),
                G::ScalarField::from(self.asset_id),
                self.initial_rho,
                self.rho,
                self.initial_randomness,
                self.randomness,
            ],
        )
        .map_err(Error::size_mismatch)?;
        Ok(comm)
    }

    pub fn get_state_for_topup(&self, amount: u64) -> Result<Self> {
        let new_balance = amount
            .checked_add(self.balance)
            .ok_or_else(|| Error::AmountTooLarge(u64::MAX))?;
        if new_balance > MAX_FEE_BALANCE {
            return Err(Error::AmountTooLarge(new_balance));
        }
        let mut new_state = self.clone();
        new_state.balance += amount;
        new_state.refresh_randomness_for_state_change();
        Ok(new_state)
    }

    pub fn get_state_for_payment(&self, fee_amount: u64) -> Result<Self> {
        if fee_amount > self.balance {
            return Err(Error::AmountTooLarge(fee_amount));
        }
        let mut new_state = self.clone();
        new_state.balance -= fee_amount;
        new_state.refresh_randomness_for_state_change();
        Ok(new_state)
    }

    pub fn refresh_randomness_for_state_change(&mut self) {
        self.rho *= self.initial_rho;
        self.randomness *= self.initial_randomness;
    }

    pub fn nullifier<CK: AccountCommitmentKeyTrait<G>>(&self, comm_key: &CK) -> G {
        (comm_key.current_rho_gen() * self.rho()).into()
    }

    #[inline]
    pub fn asset_id(&self) -> AssetId {
        self.asset_id
    }

    #[inline]
    pub fn balance(&self) -> Balance {
        self.balance
    }

    #[inline]
    pub fn rho(&self) -> G::ScalarField {
        self.rho
    }

    #[inline]
    pub fn randomness(&self) -> G::ScalarField {
        self.randomness
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct FeeAccountStateCommitment<G: AffineRepr>(pub G);

/// Generators `(g_rho + g_current_rho, g_randomness + g_current_randomness)` of the registration proof.
#[cfg(feature = "host_proofs")]
pub(crate) fn reg_comm_gens<G: AffineRepr>(
    account_comm_key: &impl AccountCommitmentKeyTrait<G>,
) -> (G, G) {
    (
        (account_comm_key.rho_gen().into_group() + account_comm_key.current_rho_gen())
            .into_affine(),
        (account_comm_key.randomness_gen().into_group()
            + account_comm_key.current_randomness_gen())
        .into_affine(),
    )
}

/// The largest divisor of `p - 1` with all prime factors below `10^7`, for the Pallas scalar field `p`.
/// `p - 1 = 2^32 * 3^2 * 1709 * 24859 * T` where `T` has no prime factor below `10^7`.
pub const PALLAS_FR_SMOOTH_ORDER: [u64; 1] = [0x16ca4b3700000000];

/// Whether `x != 0` and `x^smooth_order != 1`. With `smooth_order` the smooth part of `p - 1`, the
/// order of such `x` has a prime factor outside it.
pub fn has_large_multiplicative_order<F: Field>(x: F, smooth_order: &[u64]) -> bool {
    !x.is_zero() && !x.pow(smooth_order).is_one()
}

/// `hash_to_field` of [RFC 9380 Section 5.2](https://www.rfc-editor.org/rfc/rfc9380.html#section-5.2)
/// with `expand_message_xmd` over SHA-256 and domain `FEE_RHO_CONTEXT_DST`, of
/// `compressed(pk) || asset_id || counter` with little-endian integers. Rejects `pk` at identity.
pub fn fee_rho_context<G: AffineRepr>(
    pk: &G,
    asset_id: AssetId,
    counter: NullifierSkGenCounter,
) -> Result<G::ScalarField> {
    if pk.is_zero() {
        return Err(Error::PointAtIdentity);
    }
    let mut msg = Vec::new();
    pk.serialize_compressed(&mut msg)?;
    msg.extend(asset_id.to_le_bytes());
    msg.extend(counter.to_le_bytes());
    let hasher =
        <DefaultFieldHasher<Sha256> as HashToField<G::ScalarField>>::new(FEE_RHO_CONTEXT_DST);
    let [ctx] = hasher.hash_to_field::<1>(&msg);
    Ok(ctx)
}

/// `initial_rho = Poseidon2(rho_randomness, fee_rho_context(pk, asset_id, counter))`.
pub fn fee_initial_rho<G: AffineRepr>(
    pk: &G,
    asset_id: AssetId,
    counter: NullifierSkGenCounter,
    rho_randomness: G::ScalarField,
    poseidon_config: &Poseidon2Params<G::ScalarField>,
) -> Result<G::ScalarField> {
    let ctx = fee_rho_context(pk, asset_id, counter)?;
    Poseidon_hash_2_simple::<G::ScalarField>(rho_randomness, ctx, poseidon_config)
}

/// Commitment to the new fee account `FeeAccountState::new_given_randomness` builds. Rejects unless
/// both `initial_rho` and `initial_randomness` have `has_large_multiplicative_order`. For
/// `PALLAS_FR_SMOOTH_ORDER` their orders are then at least `10^7`, so the nullifiers
/// `g_current_rho * initial_rho^k` and blindings `initial_randomness^k` don't repeat within `10^7`
/// state changes. The device computes it from the `randomness` and `rho_randomness` it derives
/// and binds it to its auth proof.
pub fn fee_registration_account_commitment<G: AffineRepr>(
    pk: &G,
    asset_id: AssetId,
    balance: Balance,
    counter: NullifierSkGenCounter,
    randomness: G::ScalarField,
    rho_randomness: G::ScalarField,
    poseidon_config: &Poseidon2Params<G::ScalarField>,
    smooth_order: &[u64],
    account_comm_key: &impl AccountCommitmentKeyTrait<G>,
) -> Result<FeeAccountStateCommitment<G>> {
    let state = FeeAccountState::new_given_randomness(
        *pk,
        balance,
        asset_id,
        counter,
        randomness,
        rho_randomness,
        poseidon_config,
    )?;
    #[cfg(not(feature = "ignore_prover_input_sanitation"))]
    {
        if !has_large_multiplicative_order(state.initial_rho, smooth_order) {
            return Err(Error::ProofGenerationError(
                "initial_rho has small multiplicative order".to_string(),
            ));
        }
        if !has_large_multiplicative_order(state.initial_randomness, smooth_order) {
            return Err(Error::ProofGenerationError(
                "initial_randomness has small multiplicative order".to_string(),
            ));
        }
    }
    #[cfg(feature = "ignore_prover_input_sanitation")]
    let _ = smooth_order;

    state.commit(account_comm_key)
}
