use crate::account::AccountCommitmentKeyTrait;
use crate::account::common::ensure_non_zero_amount;
use crate::auth_proofs::fee_account::AuthProofFeePayment;
use crate::auth_proofs::fee_account::reg_comm_gens;
pub use crate::auth_proofs::fee_account::{
    FeeAccountState, FeeAccountStateCommitment, PALLAS_FR_SMOOTH_ORDER, fee_initial_rho,
    fee_registration_account_commitment, fee_rho_context,
};
use crate::auth_proofs::{AuthProofOnlySk, AuthProofOnlySkProtocol, DeviceTxnType};
use crate::dst;
use crate::error::*;
use crate::poseidon_impls::poseidon_2::Poseidon2Params;
use crate::poseidon_impls::poseidon_2::constraints::Poseidon_hash_2_constraints_simple;
use crate::util::{
    BPProof, append_auth_proof_and_get_challenge, bp_gens_for_vec_commitment,
    bp_gens_vec_for_randomness_relations, enforce_constraints_for_randomness_relations,
    get_verification_tuples_with_rng, handle_verification_tuple, handle_verification_tuples,
    host_rand_new_comm_anchor_challenge_contribution, init_host_rand_new_comm_anchor_protocol,
    make_ledger_nonce, prove_with_rng, verify_host_rand_new_comm_anchor,
};
use crate::{
    ASSET_ID_LABEL, INCREASE_BAL_BY_LABEL, NONCE_LABEL, NULLIFIER_SK_GEN_COUNTER_LABEL, PK_LABEL,
    RE_RANDOMIZED_PATH_LABEL, ROOT_LABEL, TXN_CHALLENGE_LABEL, TXN_EVEN_LABEL, TXN_ODD_LABEL,
    UPDATED_ACCOUNT_COMMITMENT_LABEL, add_to_transcript,
};
use ark_dlog_gadget::dlog::DiscreteLogParameters;
use ark_ec::short_weierstrass::{Affine, Projective, SWCurveConfig};
use ark_ec::{AffineRepr, CurveGroup, VariableBaseMSM};
use ark_ec_divisors::DivisorCurve;
use ark_ff::PrimeField;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::collections::BTreeMap;
use ark_std::string::ToString;
use ark_std::{UniformRand, format, vec, vec::Vec};
use bulletproofs::r1cs::{
    ConstraintSystem, LinearCombination, Prover, R1CSProof, Variable, VerificationTuple, Verifier,
};
use bulletproofs::{BulletproofGens, PedersenGens};
use curve_tree_relations::curve_tree::{Root, SelectAndRerandomizePathWithDivisorComms};
use curve_tree_relations::curve_tree_prover::CurveTreeWitnessPath;
use curve_tree_relations::parameters::SelRerandProofParametersNew;
use curve_tree_relations::range_proof::range_proof;
use dock_crypto_utils::randomized_mult_checker::RandomizedMultChecker;
use dock_crypto_utils::transcript::{MerlinTranscript, Transcript};
use polymesh_dart_common::{
    AssetId, Balance, FEE_BALANCE_BITS, MAX_FEE_BALANCE, NullifierSkGenCounter,
};
use rand_core::CryptoRngCore;
use schnorr_pok::discrete_log::{
    PokDiscreteLogProtocol, PokPedersenCommitment, PokPedersenCommitmentProtocol,
};
use schnorr_pok::partial::{
    Partial2PokPedersenCommitment, PartialPokDiscreteLog, PartialSchnorrResponse,
};
use schnorr_pok::{SchnorrChallengeContributor, SchnorrCommitment, SchnorrResponse};
use zeroize::{Zeroize, ZeroizeOnDrop};

// Aiming for 3 possible workflows:
// W1 - Solo. Single prover has all witnesses including secret key(s)
//
// W2 - Parallel. Two provers, device (ledger) has the secret key(s) and host (computer) has everything else and they run in parallel, independently.
//
// W3 - Sequential. Two provers, device (ledger) has the secret key(s) and host (computer) has everything else and they run sequentially.
//    1. host does the pre-challenge phase (commits to randomness, writes all instance in transcript), generates challenge and sends it to device.
//    2. device creates the full proof using the challenge as its instance data
//    3. device sends the proof to host.
//    4. Host does its post challenge phase where it generates the proof. Host might decide to generate new challenge based on device's proof.
//
// Following allows all 3 workflows by orchestrating functions in the appropriate order and allowing args (gen_proof takes challenge where host could give any challenge of its choice)
//
// I don't see any technical reason to have W3 but still allowing it.

pub const FEE_AMOUNT_LABEL: &'static [u8; 10] = b"fee_amount";
pub const FEE_REG_TXN_LABEL: &'static [u8; 24] = b"fee_account_registration";

// A non-split (single prover) proof proves that the account commitment is correctly formed and that prover knows the
// secret key, nullifier secret key, rho, commitment randomness, i.e. knowledge of opening
// of a commitment of the form `C = G_{aff} * sk + G_i * rho + G_j * s + ....`
//
// A split proof is created by 2 provers, one prover (more secure device like ledger) knows the secret key (might know other witnesses)
// and second prover does not know secret key but knows other witnesses. The split proof is then combination of 2 proofs, first prover's
// proof of knowledge of secret key in the public key and the second prover's proof of knowledge of other witnesses in `C' = G_i * rho + G_j * s + ....`
// Now the verifier can check that `C = C' + pk` as `pk(=G * sk)` is public

/// Proves `C - D = (g_rho + g_current_rho) * initial_rho + (g_randomness + g_current_randomness) * initial_randomness`,
/// so a registered state has `rho = initial_rho` and `randomness = initial_randomness`, and in the
/// R1CS proof `initial_rho = Poseidon2(rho_randomness, fee_rho_context(pk, asset_id, counter))`.
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct RegTxnWithoutSkProof<G: AffineRepr> {
    /// Proof of knowledge of `initial_rho, initial_randomness` in `C - D`.
    pub resp_comm: PokPedersenCommitment<G>,
    /// Bulletproof vector commitment to `rho_randomness, initial_rho`.
    pub comm_rho_bp: G,
    /// Responses for the blinding and `rho_randomness` of `comm_rho_bp`. The response for
    /// `initial_rho` is `resp_comm.response1`.
    pub resp_comm_rho_bp: PartialSchnorrResponse<G>,
    pub proof: R1CSProof<G>,
}

pub struct RegTxnProofWithoutSkProtocol<G: AffineRepr> {
    comm_protocol: PokPedersenCommitmentProtocol<G>,
    t_comm_rho_bp: SchnorrCommitment<G>,
    comm_rho_bp: G,
    comm_rho_bp_blinding: G::ScalarField,
    rho_randomness: G::ScalarField,
}

#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct RegTxnProof<G: AffineRepr> {
    pub partial: RegTxnWithoutSkProof<G>,
    pub auth_proof: AuthProofOnlySk<G>,
}

impl<G: AffineRepr> RegTxnProofWithoutSkProtocol<G> {
    /// `init_with_given_prover` with a new prover over a `FEE_REG_TXN_LABEL` transcript.
    pub fn init<'g, R: CryptoRngCore>(
        rng: &mut R,
        account: &FeeAccountState<G>,
        account_commitment: FeeAccountStateCommitment<G>,
        rho_randomness: G::ScalarField,
        counter: NullifierSkGenCounter,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &'g PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
    ) -> Result<(Self, Prover<'g, MerlinTranscript, G>)> {
        let mut prover = Prover::new(pc_gens, MerlinTranscript::new(FEE_REG_TXN_LABEL));
        let proto = Self::init_with_given_prover(
            rng,
            account,
            account_commitment,
            rho_randomness,
            counter,
            nonce,
            account_comm_key,
            pc_gens,
            bp_gens,
            poseidon_config,
            &mut prover,
        )?;
        Ok((proto, prover))
    }

    /// Initial sigma protocol, the R1CS constraints and add to transcript
    pub fn init_with_given_prover<R: CryptoRngCore>(
        rng: &mut R,
        account: &FeeAccountState<G>,
        account_commitment: FeeAccountStateCommitment<G>,
        rho_randomness: G::ScalarField,
        counter: NullifierSkGenCounter,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
        prover: &mut Prover<MerlinTranscript, G>,
    ) -> Result<Self> {
        ensure_correct_registration_state(account, counter, rho_randomness, poseidon_config)?;
        let pk = account.pk;
        let mut transcript = prover.transcript();
        add_to_transcript!(
            transcript,
            NONCE_LABEL,
            nonce,
            ASSET_ID_LABEL,
            account.asset_id(),
            NULLIFIER_SK_GEN_COUNTER_LABEL,
            counter,
            UPDATED_ACCOUNT_COMMITMENT_LABEL,
            account_commitment,
            PK_LABEL,
            pk
        );

        // D = pk + g_balance * balance + g_asset_id * asset_id
        let D = pk.into_group()
            + (account_comm_key.balance_gen() * G::ScalarField::from(account.balance()))
            + (account_comm_key.asset_id_gen() * G::ScalarField::from(account.asset_id()));
        let reduced_acc_comm = (account_commitment.0.into_group() - D).into_affine();

        let mut rho_blinding = G::ScalarField::rand(rng);
        let mut randomness_blinding = G::ScalarField::rand(rng);
        let (rho_gen, randomness_gen) = reg_comm_gens(&account_comm_key);

        // For proving Comm - D = (g_rho + g_current_rho) * initial_rho + (g_randomness + g_current_randomness) * initial_randomness
        let comm_protocol = PokPedersenCommitmentProtocol::init(
            account.initial_rho,
            rho_blinding,
            &rho_gen,
            account.initial_randomness,
            randomness_blinding,
            &randomness_gen,
        );
        randomness_blinding.zeroize();
        comm_protocol.challenge_contribution(
            &rho_gen,
            &randomness_gen,
            &reduced_acc_comm,
            dst::FEE_REG_COMM,
            &mut transcript,
        )?;

        let comm_rho_bp_blinding = G::ScalarField::rand(rng);
        let (comm_rho_bp, vars) = prover.commit_vec(
            &[rho_randomness, account.initial_rho],
            comm_rho_bp_blinding,
            bp_gens,
        );
        RegTxnWithoutSkProof::<G>::enforce_constraints(
            prover,
            &pk,
            account.asset_id(),
            counter,
            vars,
            poseidon_config,
        )?;

        let t_comm_rho_bp = SchnorrCommitment::new(
            &RegTxnWithoutSkProof::<G>::bp_gens_for_comm_rho(pc_gens, bp_gens),
            vec![
                G::ScalarField::rand(rng),
                G::ScalarField::rand(rng),
                rho_blinding,
            ],
        );
        rho_blinding.zeroize();
        let mut transcript = prover.transcript();
        t_comm_rho_bp.challenge_contribution(dst::FEE_REG_BP_RHO, &mut transcript)?;

        Ok(Self {
            comm_protocol,
            t_comm_rho_bp,
            comm_rho_bp,
            comm_rho_bp_blinding,
            rho_randomness,
        })
    }

    /// Sigma protocol responses for `challenge` and the R1CS proof of `prover`.
    pub fn gen_proof<R: CryptoRngCore>(
        mut self,
        rng: &mut R,
        challenge: &G::ScalarField,
        prover: Prover<MerlinTranscript, G>,
        bp_gens: &BulletproofGens<G>,
    ) -> Result<RegTxnWithoutSkProof<G>> {
        let resp_comm = self.comm_protocol.gen_proof(challenge);
        let mut wits = BTreeMap::new();
        wits.insert(0, self.comm_rho_bp_blinding);
        wits.insert(1, self.rho_randomness);
        let resp_comm_rho_bp = self.t_comm_rho_bp.partial_response(wits, challenge)?;
        self.comm_rho_bp_blinding.zeroize();
        self.rho_randomness.zeroize();

        let proof = prover.prove_with_rng(bp_gens, rng)?;
        Ok(RegTxnWithoutSkProof {
            resp_comm,
            comm_rho_bp: self.comm_rho_bp,
            resp_comm_rho_bp,
            proof,
        })
    }

    pub fn new<R: CryptoRngCore>(
        rng: &mut R,
        account: &FeeAccountState<G>,
        account_commitment: FeeAccountStateCommitment<G>,
        rho_randomness: G::ScalarField,
        counter: NullifierSkGenCounter,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
    ) -> Result<RegTxnWithoutSkProof<G>> {
        let (proto, mut prover) = Self::init(
            rng,
            account,
            account_commitment,
            rho_randomness,
            counter,
            nonce,
            account_comm_key,
            pc_gens,
            bp_gens,
            poseidon_config,
        )?;
        let challenge_h = prover
            .transcript()
            .challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);
        proto.gen_proof(rng, &challenge_h, prover, bp_gens)
    }
}

impl<G: AffineRepr> RegTxnWithoutSkProof<G> {
    /// Adds the instance, the sigma protocol commitments and the R1CS constraints to `verifier`.
    /// Returns `C - D`.
    pub fn challenge_contribution_with_verifier(
        &self,
        pk: &G,
        balance: Balance,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        account_commitment: &FeeAccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: &impl AccountCommitmentKeyTrait<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
        verifier: &mut Verifier<MerlinTranscript, G>,
    ) -> Result<G> {
        // The following is just defense in depth. The chain will never pass balance > MAX_FEE_BALANCE
        // and ensures that the "correct" (what was paid for) balance
        if balance > MAX_FEE_BALANCE {
            return Err(Error::AmountTooLarge(balance));
        }
        if pk.is_zero() {
            return Err(Error::PointAtIdentity);
        }
        if self.resp_comm_rho_bp.responses.len() != 2 {
            return Err(Error::DifferentNumberOfResponsesForSigmaProtocol(
                2,
                self.resp_comm_rho_bp.responses.len(),
            ));
        }

        let reduced_acc_comm = {
            let mut transcript = verifier.transcript();
            add_to_transcript!(
                transcript,
                NONCE_LABEL,
                nonce,
                ASSET_ID_LABEL,
                asset_id,
                NULLIFIER_SK_GEN_COUNTER_LABEL,
                counter,
                UPDATED_ACCOUNT_COMMITMENT_LABEL,
                account_commitment,
                PK_LABEL,
                pk
            );

            // D = pk + g_balance * balance + g_asset_id * asset_id
            let D = pk.into_group()
                + (account_comm_key.balance_gen() * G::ScalarField::from(balance))
                + (account_comm_key.asset_id_gen() * G::ScalarField::from(asset_id));
            let reduced_acc_comm = (account_commitment.0.into_group() - D).into_affine();
            let (rho_gen, randomness_gen) = reg_comm_gens(account_comm_key);
            self.resp_comm.challenge_contribution(
                &rho_gen,
                &randomness_gen,
                &reduced_acc_comm,
                dst::FEE_REG_COMM,
                &mut transcript,
            )?;
            reduced_acc_comm
        };

        let vars = verifier.commit_vec(2, self.comm_rho_bp);
        Self::enforce_constraints(verifier, pk, asset_id, counter, vars, poseidon_config)?;

        let mut transcript = verifier.transcript();
        self.resp_comm_rho_bp
            .challenge_contribution(dst::FEE_REG_BP_RHO, &mut transcript)?;
        Ok(reduced_acc_comm)
    }

    /// Verifies the sigma protocols for `challenge`. `reduced_acc_comm` is the output of
    /// `challenge_contribution_with_verifier`.
    pub fn verify_with_challenge(
        &self,
        reduced_acc_comm: G,
        account_comm_key: &impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        challenge: &G::ScalarField,
        mut rmc: Option<&mut RandomizedMultChecker<G>>,
    ) -> Result<()> {
        let (rho_gen, randomness_gen) = reg_comm_gens(account_comm_key);
        verify_or_rmc_3!(
            rmc,
            self.resp_comm,
            "Account commitment proof verification failed",
            reduced_acc_comm,
            rho_gen,
            randomness_gen,
            challenge,
        );

        let mut missing_resps = BTreeMap::new();
        missing_resps.insert(2, self.resp_comm.response1);
        verify_partial_schnorr_resp_or_rmc!(
            rmc,
            self.resp_comm_rho_bp,
            Self::bp_gens_for_comm_rho(pc_gens, bp_gens).to_vec(),
            self.comm_rho_bp,
            challenge,
            missing_resps,
        );
        Ok(())
    }

    /// `initial_rho = Poseidon2(rho_randomness, fee_rho_context(pk, asset_id, counter))` over the
    /// committed `[rho_randomness, initial_rho]`.
    fn enforce_constraints<CS: ConstraintSystem<G::ScalarField>>(
        cs: &mut CS,
        pk: &G,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        mut vars: Vec<Variable<G::ScalarField>>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
    ) -> Result<()> {
        // Unwrap is fine because caller creates the committed_variables list
        let var_initial_rho = vars.pop().unwrap();
        let var_rho_randomness = vars.pop().unwrap();
        let ctx = LinearCombination::from(fee_rho_context(pk, asset_id, counter)?);
        let lc_initial_rho = Poseidon_hash_2_constraints_simple(
            cs,
            var_rho_randomness.into(),
            ctx,
            poseidon_config,
        )?;
        cs.constrain(lc_initial_rho - var_initial_rho);
        Ok(())
    }

    fn bp_gens_for_comm_rho(pc_gens: &PedersenGens<G>, bp_gens: &BulletproofGens<G>) -> [G; 3] {
        let mut gens = bp_gens_for_vec_commitment(2, bp_gens);
        [
            pc_gens.B_blinding,
            gens.next().unwrap(),
            gens.next().unwrap(),
        ]
    }
}

impl<G: AffineRepr> RegTxnProof<G> {
    pub fn new<R: CryptoRngCore>(
        rng: &mut R,
        sk: G::ScalarField,
        account: &FeeAccountState<G>,
        account_commitment: FeeAccountStateCommitment<G>,
        rho_randomness: G::ScalarField,
        counter: NullifierSkGenCounter,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
    ) -> Result<Self> {
        let pk = account.pk;
        let sk_gen = account_comm_key.sk_gen();
        let (partial, mut prover) = RegTxnProofWithoutSkProtocol::init(
            rng,
            account,
            account_commitment,
            rho_randomness,
            counter,
            nonce,
            account_comm_key,
            pc_gens,
            bp_gens,
            poseidon_config,
        )?;

        let auth_protocol =
            AuthProofOnlySkProtocol::init(rng, sk, &pk, &sk_gen, prover.transcript())?;

        let challenge = prover
            .transcript()
            .challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);
        let auth_proof = auth_protocol.gen_proof(&challenge);

        let partial = partial.gen_proof(rng, &challenge, prover, bp_gens)?;

        Ok(Self {
            partial,
            auth_proof,
        })
    }

    pub fn verify<R: CryptoRngCore>(
        &self,
        rng: &mut R,
        pk: &G,
        balance: Balance,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        account_commitment: &FeeAccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
        mut rmc: Option<&mut RandomizedMultChecker<G>>,
    ) -> Result<()> {
        let tuple = self.verify_and_return_tuples(
            rng,
            pk,
            balance,
            asset_id,
            counter,
            account_commitment,
            nonce,
            account_comm_key,
            pc_gens,
            bp_gens,
            poseidon_config,
            rmc.as_deref_mut(),
        )?;
        handle_verification_tuple(tuple, pc_gens, bp_gens, rmc)
    }

    pub fn verify_and_return_tuples<R: CryptoRngCore>(
        &self,
        rng: &mut R,
        pk: &G,
        balance: Balance,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        account_commitment: &FeeAccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
        mut rmc: Option<&mut RandomizedMultChecker<G>>,
    ) -> Result<VerificationTuple<G>> {
        let mut verifier = Verifier::new(MerlinTranscript::new(FEE_REG_TXN_LABEL));
        let reduced_acc_comm = self.partial.challenge_contribution_with_verifier(
            pk,
            balance,
            asset_id,
            counter,
            account_commitment,
            nonce,
            &account_comm_key,
            poseidon_config,
            &mut verifier,
        )?;

        let sk_gen = account_comm_key.sk_gen();
        self.auth_proof
            .challenge_contribution(pk, &sk_gen, verifier.transcript())?;

        let challenge = verifier
            .transcript()
            .challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        self.auth_proof
            .verify_given_challenge(pk, &sk_gen, &challenge, rmc.as_deref_mut())?;

        self.partial.verify_with_challenge(
            reduced_acc_comm,
            &account_comm_key,
            pc_gens,
            bp_gens,
            &challenge,
            rmc,
        )?;

        Ok(verifier.verification_scalars_and_points_with_rng(&self.partial.proof, rng)?)
    }

    pub fn verify_split<R: CryptoRngCore>(
        &self,
        rng: &mut R,
        pk: &G,
        balance: Balance,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        account_commitment: &FeeAccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
        mut rmc: Option<&mut RandomizedMultChecker<G>>,
    ) -> Result<()> {
        let tuple = self.verify_split_and_return_tuples(
            rng,
            pk,
            balance,
            asset_id,
            counter,
            account_commitment,
            nonce,
            account_comm_key,
            pc_gens,
            bp_gens,
            poseidon_config,
            rmc.as_deref_mut(),
        )?;
        handle_verification_tuple(tuple, pc_gens, bp_gens, rmc)
    }

    pub fn verify_split_and_return_tuples<R: CryptoRngCore>(
        &self,
        rng: &mut R,
        pk: &G,
        balance: Balance,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        account_commitment: &FeeAccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        pc_gens: &PedersenGens<G>,
        bp_gens: &BulletproofGens<G>,
        poseidon_config: &Poseidon2Params<G::ScalarField>,
        mut rmc: Option<&mut RandomizedMultChecker<G>>,
    ) -> Result<VerificationTuple<G>> {
        let mut verifier = Verifier::new(MerlinTranscript::new(FEE_REG_TXN_LABEL));
        let reduced_acc_comm = self.partial.challenge_contribution_with_verifier(
            pk,
            balance,
            asset_id,
            counter,
            account_commitment,
            nonce,
            &account_comm_key,
            poseidon_config,
            &mut verifier,
        )?;
        let challenge_h_v = verifier
            .transcript()
            .challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        let ledger_nonce_v = make_ledger_nonce(&challenge_h_v, nonce)?;

        self.auth_proof.verify_with_account_commitment(
            *pk,
            &account_commitment.0,
            &ledger_nonce_v,
            &DeviceTxnType::FeeAccountRegistration { asset_id, balance },
            &account_comm_key.sk_gen(),
            rmc.as_deref_mut(),
        )?;

        let challenge_h_final_v =
            append_auth_proof_and_get_challenge(&self.auth_proof, verifier.transcript())?;

        self.partial.verify_with_challenge(
            reduced_acc_comm,
            &account_comm_key,
            pc_gens,
            bp_gens,
            &challenge_h_final_v,
            rmc,
        )?;

        Ok(verifier.verification_scalars_and_points_with_rng(&self.partial.proof, rng)?)
    }
}

fn ensure_correct_registration_state<G: AffineRepr>(
    account: &FeeAccountState<G>,
    counter: NullifierSkGenCounter,
    rho_randomness: G::ScalarField,
    poseidon_config: &Poseidon2Params<G::ScalarField>,
) -> Result<()> {
    #[cfg(feature = "ignore_prover_input_sanitation")]
    {
        let _ = (account, counter, rho_randomness, poseidon_config);
        return Ok(());
    }

    #[cfg(not(feature = "ignore_prover_input_sanitation"))]
    {
        use ark_ff::Zero;
        if account.balance() > MAX_FEE_BALANCE {
            return Err(Error::AmountTooLarge(account.balance()));
        }
        if account.rho != account.initial_rho || account.randomness != account.initial_randomness {
            return Err(Error::RegistrationError(
                "Registered fee account state must have rho = initial_rho and randomness = initial_randomness"
                    .to_string(),
            ));
        }
        if account.initial_rho.is_zero() || account.initial_randomness.is_zero() {
            return Err(Error::RegistrationError(
                "Registered fee account state must have non-zero initial_rho and initial_randomness"
                    .to_string(),
            ));
        }
        if account.initial_rho
            != fee_initial_rho(
                &account.pk,
                account.asset_id(),
                counter,
                rho_randomness,
                poseidon_config,
            )?
        {
            return Err(Error::RegistrationError(
                "Registered fee account state must have initial_rho = Poseidon2(rho_randomness, fee_rho_context)"
                    .to_string(),
            ));
        }
        Ok(())
    }
}

#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct FeeAccountTopupTxnWithoutSkProof<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: SWCurveConfig<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: SWCurveConfig<ScalarField = F1, BaseField = F0> + Clone + Copy,
> {
    pub r1cs_proof: Option<BPProof<G0, G1>>,
    /// This contains the old account state, but re-randomized (as re-randomized leaf)
    pub re_randomized_path: SelectAndRerandomizePathWithDivisorComms<L, G0, G1>,
    /// Schnorr proof for both account commitments (T-values + responses), without secret key
    pub account_comm_proof: AccountCommitmentsWithoutSkProof<G0>,
    /// Commitment to `[initial_rho, rho_old, rho_new, initial_randomness, randomness_old, randomness_new]`
    /// used by the BP relation `rho_new = rho_old * initial_rho` and the analogous randomness relation
    pub comm_bp_randomness_relations: Affine<G0>,
    /// Responses for the BP randomness-relations Schnorr proof. Only contains the response for
    /// `comm_bp_randomness_relations`' blinding; the other responses are shared with `account_comm_proof`.
    pub resp_bp_randomness_relations: PartialSchnorrResponse<Affine<G0>>,
    /// Commitment to randomness and response for proving correctness of nullifier using Schnorr protocol (step 1 and 3 of Schnorr)
    pub resp_null: PartialPokDiscreteLog<Affine<G0>>,
    /// Commitment to the balance in new account commitment (which becomes new leaf) used with Bulletproof
    pub comm_new_bal: Affine<G0>,
    /// Response for Sigma protocol for proving knowledge of balance in `comm_new_bal`
    pub resp_bp: Partial2PokPedersenCommitment<Affine<G0>>,
}

pub struct FeeAccountTopupTxnWithoutSkProtocol<
    F0: PrimeField,
    F1: PrimeField,
    G0: SWCurveConfig<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: SWCurveConfig<ScalarField = F1, BaseField = F0> + Clone + Copy,
    const L: usize,
> {
    acc_comm: AccountCommitmentsWithoutSkProtocol<G0>,
    bp_randomness_relations: FeeRandomnessRelationsProtocol<Affine<G0>>,
    t_null: PokDiscreteLogProtocol<Affine<G0>>,
    t_bp: PokPedersenCommitmentProtocol<Affine<G0>>,
    re_randomized_path: SelectAndRerandomizePathWithDivisorComms<L, G0, G1>,
    comm_new_bal: Affine<G0>,
    rerandomization: F0,
    old_account_state: FeeAccountState<Affine<G0>>,
    new_account_state: FeeAccountState<Affine<G0>>,
}

#[cfg_attr(
    all(test, feature = "nightly_mocking_tests"),
    mocktopus::macros::mockable
)]
impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeeAccountTopupTxnWithoutSkProtocol<F0, F1, G0, G1, L>
{
    /// Initializes sigma protocol, derives the challenge, creates proof for them and the R1CS proof.
    pub fn new<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
        CK: AccountCommitmentKeyTrait<Affine<G0>>,
    >(
        rng: &mut R,
        increase_bal_by: Balance,
        account: FeeAccountState<Affine<G0>>,
        updated_account: FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: CK,
    ) -> Result<(
        FeeAccountTopupTxnWithoutSkProof<L, F0, F1, G0, G1>,
        Affine<G0>,
    )> {
        let (proto, mut even_prover, odd_prover, nullifier) =
            Self::init::<_, Parameters0, Parameters1, _>(
                rng,
                increase_bal_by,
                account,
                updated_account,
                updated_account_commitment,
                leaf_path,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
            )?;

        let challenge_h = even_prover
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);
        let mut partial = proto.gen_proof(&challenge_h)?;

        let (even_proof, odd_proof) = prove_with_rng(
            even_prover,
            odd_prover,
            &account_tree_params.even_parameters.bp_gens(),
            &account_tree_params.odd_parameters.bp_gens(),
            rng,
        )?;
        partial.r1cs_proof = Some(BPProof {
            even_proof,
            odd_proof,
        });

        Ok((partial, nullifier))
    }

    pub fn init<
        'a,
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
        CK: AccountCommitmentKeyTrait<Affine<G0>>,
    >(
        rng: &mut R,
        increase_bal_by: Balance,
        account: FeeAccountState<Affine<G0>>,
        updated_account: FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &'a SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: CK,
    ) -> Result<(
        Self,
        Prover<'a, MerlinTranscript, Affine<G0>>,
        Prover<'a, MerlinTranscript, Affine<G1>>,
        Affine<G0>,
    )> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_prover = Prover::new(
            &account_tree_params.even_parameters.sl_params.pc_gens(),
            even_transcript,
        );
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_prover = Prover::new(
            &account_tree_params.odd_parameters.sl_params.pc_gens(),
            odd_transcript,
        );

        let (proto, nullifier) = Self::init_with_given_prover::<_, Parameters0, Parameters1, _>(
            rng,
            increase_bal_by,
            account,
            updated_account,
            updated_account_commitment,
            leaf_path,
            root,
            nonce,
            account_tree_params,
            account_comm_key,
            &mut even_prover,
            &mut odd_prover,
        )?;

        Ok((proto, even_prover, odd_prover, nullifier))
    }

    pub fn init_with_given_prover<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
        CK: AccountCommitmentKeyTrait<Affine<G0>>,
    >(
        rng: &mut R,
        increase_bal_by: Balance,
        account: FeeAccountState<Affine<G0>>,
        updated_account: FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: CK,
        even_prover: &mut Prover<MerlinTranscript, Affine<G0>>,
        odd_prover: &mut Prover<MerlinTranscript, Affine<G1>>,
    ) -> Result<(Self, Affine<G0>)> {
        ensure_non_zero_amount(increase_bal_by)?;
        #[cfg(not(feature = "ignore_prover_input_sanitation"))]
        leaf_path.check_height_for_root(root)?;

        let pk = &account.pk;
        let (re_randomized_path, rerandomization) = leaf_path
            .select_and_rerandomize_prover_gadget_new::<_, Parameters0, Parameters1>(
                even_prover,
                odd_prover,
                account_tree_params,
                rng,
                None,
            )?;

        let mut transcript = even_prover.transcript();

        add_to_transcript!(
            transcript,
            ROOT_LABEL,
            root,
            RE_RANDOMIZED_PATH_LABEL,
            re_randomized_path,
            NONCE_LABEL,
            nonce,
            PK_LABEL,
            pk,
            ASSET_ID_LABEL,
            account.asset_id(),
            INCREASE_BAL_BY_LABEL,
            increase_bal_by,
            UPDATED_ACCOUNT_COMMITMENT_LABEL,
            updated_account_commitment
        );

        let b_blinding = account_tree_params
            .even_parameters
            .sl_params
            .pc_gens()
            .B_blinding;

        let acc_comm = AccountCommitmentsWithoutSkProtocol::init(
            rng,
            account_comm_key.clone(),
            b_blinding,
            None,
        );

        let nullifier_gen = account_comm_key.current_rho_gen();
        let nullifier = account.nullifier(&account_comm_key);
        let new_balance = F0::from(updated_account.balance());

        acc_comm
            .t_acc_old
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_OLD_WITHOUT_SK, &mut transcript)?;
        acc_comm
            .t_acc_new
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_NEW_WITHOUT_SK, &mut transcript)?;

        let acc_old = <Projective<G0> as VariableBaseMSM>::msm_unchecked(
            &acc_old_gens_without_sk(&account_comm_key, b_blinding),
            &[
                new_balance,
                account.rho(),
                account.initial_rho,
                account.randomness(),
                account.initial_randomness,
                rerandomization,
            ],
        )
        .into_affine();
        let acc_new = <Projective<G0> as VariableBaseMSM>::msm_unchecked(
            &acc_new_gens_without_sk(&account_comm_key),
            &[
                new_balance,
                updated_account.rho(),
                updated_account.initial_rho,
                updated_account.randomness(),
                updated_account.initial_randomness,
            ],
        )
        .into_affine();

        transcript.append(b"acc_comm_old", &acc_old);
        transcript.append(b"acc_comm_new", &acc_new);

        let _ = transcript;

        let bp_randomness_relations = init_bp_randomness_relations::<_, G0>(
            rng,
            &account,
            &updated_account,
            &acc_comm.blindings,
            even_prover,
            &account_tree_params.even_parameters.sl_params.pc_gens(),
            &account_tree_params.even_parameters.bp_gens(),
        );

        let t_null = Self::nullifier_proto(
            account.rho(),
            acc_comm.blindings.old_rho_blinding,
            &nullifier_gen,
        );
        {
            let mut transcript = even_prover.transcript();
            bp_randomness_relations
                .t_bp
                .challenge_contribution(dst::BP_RANDOMNESS_RELATIONS, &mut transcript)?;
            t_null.challenge_contribution(
                &nullifier_gen,
                &nullifier,
                dst::FEE_NULLIFIER,
                &mut transcript,
            )?;
        }

        let (comm_new_bal, t_bp) = Self::enforce_range_and_init_proto(
            rng,
            updated_account.balance(),
            acc_comm.blindings.new_balance_blinding,
            even_prover,
            &account_tree_params.even_parameters.sl_params.pc_gens().B,
            &account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
        )?;

        let mut transcript = even_prover.transcript();

        t_bp.challenge_contribution(
            &account_tree_params.even_parameters.sl_params.pc_gens().B,
            &account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
            &comm_new_bal,
            dst::FEE_BP_BALANCE,
            &mut transcript,
        )?;

        Ok((
            Self {
                acc_comm,
                bp_randomness_relations,
                t_null,
                t_bp,
                re_randomized_path,
                comm_new_bal,
                rerandomization,
                old_account_state: account,
                new_account_state: updated_account,
            },
            nullifier,
        ))
    }

    fn nullifier_proto(
        rho: F0,
        rho_blinding: F0,
        nullifier_gen: &Affine<G0>,
    ) -> PokDiscreteLogProtocol<Affine<G0>> {
        PokDiscreteLogProtocol::init(rho, rho_blinding, nullifier_gen)
    }

    fn enforce_range_and_init_proto<R: CryptoRngCore>(
        rng: &mut R,
        balance: Balance,
        new_balance_blinding: F0,
        even_prover: &mut Prover<MerlinTranscript, Affine<G0>>,
        b: &Affine<G0>,
        b_blinding: &Affine<G0>,
    ) -> Result<(Affine<G0>, PokPedersenCommitmentProtocol<Affine<G0>>)> {
        let mut new_balance = F0::from(balance);
        let mut comm_bp_blinding = F0::rand(rng);

        // Range proof on new balance to ensure it's non-negative.
        let (comm_new_bal, new_bal_var) = even_prover.commit(new_balance, comm_bp_blinding);
        range_proof(
            even_prover,
            new_bal_var.into(),
            Some(balance as u128),
            FEE_BALANCE_BITS.into(),
        )?;

        let t_bp = PokPedersenCommitmentProtocol::init(
            new_balance,
            new_balance_blinding,
            b,
            comm_bp_blinding,
            F0::rand(rng),
            b_blinding,
        );

        new_balance.zeroize();
        comm_bp_blinding.zeroize();
        Ok((comm_new_bal, t_bp))
    }

    pub fn gen_proof(
        mut self,
        challenge: &F0,
    ) -> Result<FeeAccountTopupTxnWithoutSkProof<L, F0, F1, G0, G1>> {
        let account_comm_proof = self.acc_comm.gen_proof(
            challenge,
            F0::from(self.new_account_state.balance),
            self.old_account_state.rho,
            self.old_account_state.initial_rho,
            self.old_account_state.randomness,
            self.old_account_state.initial_randomness,
            self.rerandomization,
            self.new_account_state.rho,
            self.new_account_state.randomness,
            None,
        )?;

        self.rerandomization.zeroize();

        let resp_null = self.t_null.gen_partial_proof();
        let resp_bp = self.t_bp.gen_partial2_proof(challenge);

        let mut comm_bp_blinding = self.bp_randomness_relations.comm_blinding;
        let comm_bp_randomness_relations = self.bp_randomness_relations.comm;
        let resp_bp_randomness_relations = self
            .bp_randomness_relations
            .t_bp
            .partial_response(BTreeMap::from([(0, comm_bp_blinding)]), challenge)?;
        comm_bp_blinding.zeroize();

        Ok(FeeAccountTopupTxnWithoutSkProof {
            r1cs_proof: None,
            re_randomized_path: self.re_randomized_path,
            account_comm_proof,
            comm_bp_randomness_relations,
            resp_bp_randomness_relations,
            resp_null,
            comm_new_bal: self.comm_new_bal,
            resp_bp,
        })
    }
}

impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeeAccountTopupTxnWithoutSkProof<L, F0, F1, G0, G1>
{
    pub fn challenge_contribution<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(
        Verifier<MerlinTranscript, Affine<G0>>,
        Verifier<MerlinTranscript, Affine<G1>>,
    )> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_verifier = Verifier::<_, Affine<G0>>::new(even_transcript);
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_verifier = Verifier::<_, Affine<G1>>::new(odd_transcript);
        let (_old, _new) = self.challenge_contribution_with_verifier::<Parameters0, Parameters1>(
            pk,
            asset_id,
            increase_bal_by,
            updated_account_commitment,
            nullifier,
            root,
            nonce,
            account_tree_params,
            account_comm_key,
            &mut even_verifier,
            &mut odd_verifier,
        )?;
        Ok((even_verifier, odd_verifier))
    }

    pub fn challenge_contribution_with_verifier<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        even_verifier: &mut Verifier<MerlinTranscript, Affine<G0>>,
        odd_verifier: &mut Verifier<MerlinTranscript, Affine<G1>>,
        // Returns `(acc_old, acc_new)` so the paired verify phase can skip recomputing them.
    ) -> Result<(Affine<G0>, Affine<G0>)> {
        // Identity nullifier means `rho = 0`
        if nullifier.is_zero() {
            return Err(Error::PointAtIdentity);
        }
        self.re_randomized_path
            .select_and_rerandomize_verifier_gadget::<Parameters0, Parameters1>(
                root,
                even_verifier,
                odd_verifier,
                account_tree_params,
            )?;

        let mut transcript = even_verifier.transcript();

        add_to_transcript!(
            transcript,
            ROOT_LABEL,
            root,
            RE_RANDOMIZED_PATH_LABEL,
            self.re_randomized_path,
            NONCE_LABEL,
            nonce,
            PK_LABEL,
            pk,
            ASSET_ID_LABEL,
            asset_id,
            INCREASE_BAL_BY_LABEL,
            increase_bal_by,
            UPDATED_ACCOUNT_COMMITMENT_LABEL,
            updated_account_commitment
        );

        let nullifier_gen = account_comm_key.current_rho_gen();

        self.account_comm_proof
            .resp_acc_old
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_OLD_WITHOUT_SK, &mut transcript)?;
        self.account_comm_proof
            .resp_acc_new
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_NEW_WITHOUT_SK, &mut transcript)?;

        let asset_id_comm = account_comm_key.asset_id_gen() * F0::from(asset_id);
        let reduce = (pk + asset_id_comm).into_affine();
        let acc_old = (self.re_randomized_path.path.get_rerandomized_leaf()? - reduce
            + (account_comm_key.balance_gen() * F0::from(increase_bal_by)))
        .into_affine();
        let acc_new = (updated_account_commitment.0 - reduce).into_affine();
        transcript.append(b"acc_comm_old", &acc_old);
        transcript.append(b"acc_comm_new", &acc_new);

        // Drop reference to borrow even_verifier below
        let _ = transcript;

        // Enforce the randomness relations `rho_new = rho_old * initial_rho` and
        // `randomness_new = randomness_old * initial_randomness`, and absorb the BP T-value.
        let mut bp_vars = even_verifier.commit_vec(6, self.comm_bp_randomness_relations);
        enforce_constraints_for_randomness_relations(even_verifier, &mut bp_vars);

        let mut transcript = even_verifier.transcript();
        self.resp_bp_randomness_relations
            .challenge_contribution(dst::BP_RANDOMNESS_RELATIONS, &mut transcript)?;

        self.resp_null.challenge_contribution(
            &nullifier_gen,
            &nullifier,
            dst::FEE_NULLIFIER,
            &mut transcript,
        )?;

        // Drop reference to borrow even_verifier below
        let _ = transcript;

        let new_bal_var = even_verifier.commit(self.comm_new_bal);

        range_proof(
            even_verifier,
            new_bal_var.into(),
            None,
            FEE_BALANCE_BITS.into(),
        )?;

        let mut transcript = even_verifier.transcript();

        self.resp_bp.challenge_contribution(
            &account_tree_params.even_parameters.sl_params.pc_gens().B,
            &account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
            &self.comm_new_bal,
            dst::FEE_BP_BALANCE,
            &mut transcript,
        )?;

        Ok((acc_old, acc_new))
    }

    /// `precomputed_acc_old_new` is `(acc_old, acc_new)` from the paired challenge phase; `None`
    /// recomputes them (same values).
    pub fn verify_with_challenge<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        challenge: &F0,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
        precomputed_acc_old_new: Option<(Affine<G0>, Affine<G0>)>,
    ) -> Result<()> {
        if increase_bal_by == 0 {
            return Err(Error::ZeroAmount);
        }
        if self.account_comm_proof.resp_acc_old.len() != 6 {
            return Err(Error::DifferentNumberOfResponsesForSigmaProtocol(
                6,
                self.account_comm_proof.resp_acc_old.len(),
            ));
        }
        if self.account_comm_proof.resp_acc_new.responses.len() != 2 {
            return Err(Error::DifferentNumberOfResponsesForSigmaProtocol(
                2,
                self.account_comm_proof.resp_acc_new.responses.len(),
            ));
        }

        let (acc_old, acc_new) = match precomputed_acc_old_new {
            Some(acc_old_new) => acc_old_new,
            None => {
                let asset_id_comm = account_comm_key.asset_id_gen() * F0::from(asset_id);
                let increase_bal_by = F0::from(increase_bal_by);
                let reduce = pk + asset_id_comm;
                let acc_old = (self.re_randomized_path.path.get_rerandomized_leaf()? - reduce
                    + (account_comm_key.balance_gen() * increase_bal_by))
                    .into_affine();
                let acc_new = (updated_account_commitment.0.into_group() - reduce).into_affine();
                (acc_old, acc_new)
            }
        };
        let mut missing_resps = BTreeMap::new();
        missing_resps.insert(0, self.account_comm_proof.resp_acc_old.0[0]); // balance
        // `initial_rho` and `initial_randomness` are unchanged between old and new commitments.
        missing_resps.insert(2, self.account_comm_proof.resp_acc_old.0[2]);
        missing_resps.insert(4, self.account_comm_proof.resp_acc_old.0[4]);

        let nullifier_gen = account_comm_key.current_rho_gen();

        verify_schnorr_resp_or_rmc!(
            rmc,
            self.account_comm_proof.resp_acc_old,
            acc_old_gens_without_sk(
                &account_comm_key,
                account_tree_params
                    .even_parameters
                    .sl_params
                    .pc_gens()
                    .B_blinding,
            )
            .to_vec(),
            acc_old,
            challenge,
        );
        verify_partial_schnorr_resp_or_rmc!(
            rmc,
            self.account_comm_proof.resp_acc_new,
            acc_new_gens_without_sk(&account_comm_key).to_vec(),
            acc_new,
            challenge,
            missing_resps,
        );
        // The BP randomness-relations proof shares its witness responses with the account
        // commitment proofs. Index mapping:
        // 1 = initial_rho, 2 = rho_old, 3 = rho_new, 4 = initial_randomness,
        // 5 = randomness_old, 6 = randomness_new (0 is the BP commitment blinding).
        let mut missing_resps_bp = BTreeMap::new();
        missing_resps_bp.insert(1, self.account_comm_proof.resp_acc_old.0[2]);
        missing_resps_bp.insert(2, self.account_comm_proof.resp_acc_old.0[1]);
        missing_resps_bp.insert(3, *self.account_comm_proof.resp_acc_new.get_response(1)?);
        missing_resps_bp.insert(4, self.account_comm_proof.resp_acc_old.0[4]);
        missing_resps_bp.insert(5, self.account_comm_proof.resp_acc_old.0[3]);
        missing_resps_bp.insert(6, *self.account_comm_proof.resp_acc_new.get_response(3)?);
        verify_partial_schnorr_resp_or_rmc!(
            rmc,
            self.resp_bp_randomness_relations,
            bp_gens_vec_for_randomness_relations(
                &account_tree_params.even_parameters.sl_params.pc_gens(),
                &account_tree_params.even_parameters.bp_gens(),
            )
            .to_vec(),
            self.comm_bp_randomness_relations,
            challenge,
            missing_resps_bp,
        );
        // rho matches the one in nullifier
        verify_or_rmc_2!(
            rmc,
            self.resp_null,
            "Nullifier verification failed",
            nullifier,
            nullifier_gen,
            challenge,
            &self.account_comm_proof.resp_acc_old.0[1],
        );
        // Amount matches the one in response for old account commitment
        verify_or_rmc_3!(
            rmc,
            self.resp_bp,
            "Sigma protocol for Bulletproof commitment failed",
            self.comm_new_bal,
            account_tree_params.even_parameters.sl_params.pc_gens().B,
            account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
            challenge,
            &self.account_comm_proof.resp_acc_old.0[0],
        );
        Ok(())
    }

    pub fn verify_sigma_protocols<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(
        Verifier<MerlinTranscript, Affine<G0>>,
        Verifier<MerlinTranscript, Affine<G1>>,
    )> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_verifier = Verifier::<_, Affine<G0>>::new(even_transcript);
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_verifier = Verifier::<_, Affine<G1>>::new(odd_transcript);
        // Call the challenge phase directly to reuse `(acc_old, acc_new)` in the verify phase.
        let (acc_old, acc_new) = self
            .challenge_contribution_with_verifier::<Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key.clone(),
                &mut even_verifier,
                &mut odd_verifier,
            )?;
        let challenge_h = even_verifier
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);
        self.verify_with_challenge::<Parameters0, Parameters1>(
            pk,
            asset_id,
            increase_bal_by,
            updated_account_commitment,
            nullifier,
            account_tree_params,
            account_comm_key,
            &challenge_h,
            None,
            Some((acc_old, acc_new)),
        )?;
        Ok((even_verifier, odd_verifier))
    }

    /// Returns R1CS verification tuples after sigma check.
    /// Equivalent to `verify` (Phase 1 + sigma) followed by `get_verification_tuples_with_rng`.
    pub fn verify_and_return_tuples<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
    ) -> Result<(VerificationTuple<Affine<G0>>, VerificationTuple<Affine<G1>>)> {
        let (even_verifier, odd_verifier) = self
            .verify_sigma_protocols::<Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
            )?;
        let r1cs_proof = self
            .r1cs_proof
            .as_ref()
            .ok_or_else(|| Error::ProofVerificationError("R1CS proof is missing".to_string()))?;
        get_verification_tuples_with_rng(
            even_verifier,
            odd_verifier,
            &r1cs_proof.even_proof,
            &r1cs_proof.odd_proof,
            rng,
        )
    }

    pub fn verify<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        rmc: Option<(
            &mut RandomizedMultChecker<Affine<G0>>,
            &mut RandomizedMultChecker<Affine<G1>>,
        )>,
    ) -> Result<()> {
        let (even_tuple, odd_tuple) = self
            .verify_and_return_tuples::<_, Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                rng,
            )?;
        handle_verification_tuples(even_tuple, odd_tuple, account_tree_params, rmc)
    }
}

/// Topup proof done in solo mode
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct FeeAccountTopupTxnProof<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: SWCurveConfig<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: SWCurveConfig<ScalarField = F1, BaseField = F0> + Clone + Copy,
> {
    /// Proof that account commitments transitioned correctly and range proof works
    pub partial: FeeAccountTopupTxnWithoutSkProof<L, F0, F1, G0, G1>,
    /// Authorization proof for proving knowledge of secret key in the public key
    pub auth_proof: AuthProofOnlySk<Affine<G0>>,
}

impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeeAccountTopupTxnProof<L, F0, F1, G0, G1>
{
    /// `pk` is the public key of the investor who is topping up his fee account
    /// and has the same secret key as the one in `account`
    pub fn new<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        rng: &mut R,
        sk: G0::ScalarField,
        increase_bal_by: Balance,
        account: &FeeAccountState<Affine<G0>>,
        updated_account: &FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(Self, Affine<G0>)> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_prover = Prover::new(
            &account_tree_params.even_parameters.sl_params.pc_gens(),
            even_transcript,
        );
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_prover = Prover::new(
            &account_tree_params.odd_parameters.sl_params.pc_gens(),
            odd_transcript,
        );

        let (mut proof, nullifier) = Self::new_with_given_prover::<_, Parameters0, Parameters1>(
            rng,
            sk,
            increase_bal_by,
            account,
            updated_account,
            updated_account_commitment,
            leaf_path,
            root,
            nonce,
            account_tree_params,
            account_comm_key,
            &mut even_prover,
            &mut odd_prover,
        )?;

        let (even_proof, odd_proof) = prove_with_rng(
            even_prover,
            odd_prover,
            &account_tree_params.even_parameters.bp_gens(),
            &account_tree_params.odd_parameters.bp_gens(),
            rng,
        )?;

        proof.partial.r1cs_proof = Some(BPProof {
            even_proof,
            odd_proof,
        });

        Ok((proof, nullifier))
    }

    pub fn new_with_given_prover<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        rng: &mut R,
        sk: G0::ScalarField,
        increase_bal_by: Balance,
        account: &FeeAccountState<Affine<G0>>,
        updated_account: &FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        even_prover: &mut Prover<MerlinTranscript, Affine<G0>>,
        odd_prover: &mut Prover<MerlinTranscript, Affine<G1>>,
    ) -> Result<(Self, Affine<G0>)> {
        ensure_correct_account_state(account, updated_account, increase_bal_by, false)?;

        let pk_gen = account_comm_key.sk_gen();

        // Initialize proving for all except secret key
        let (partial_proto, nullifier) =
            FeeAccountTopupTxnWithoutSkProtocol::init_with_given_prover::<
                _,
                Parameters0,
                Parameters1,
                _,
            >(
                rng,
                increase_bal_by,
                account.clone(),
                updated_account.clone(),
                updated_account_commitment,
                leaf_path,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                even_prover,
                odd_prover,
            )?;

        // Initialize proving for secret key
        let mut transcript = even_prover.transcript();
        let auth_protocol =
            AuthProofOnlySkProtocol::init(rng, sk, &account.pk, &pk_gen, &mut transcript)?;

        let challenge = transcript.challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        // Generate proof for both
        let partial = partial_proto.gen_proof(&challenge)?;
        let auth_proof = auth_protocol.gen_proof(&challenge);

        Ok((
            Self {
                auth_proof,
                partial,
            },
            nullifier,
        ))
    }

    pub fn verify_split<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<(
            &mut RandomizedMultChecker<Affine<G0>>,
            &mut RandomizedMultChecker<Affine<G1>>,
        )>,
    ) -> Result<()> {
        let rmc_0 = match rmc.as_mut() {
            Some((rmc_0, _)) => Some(&mut **rmc_0),
            None => None,
        };

        let (even_tuple, odd_tuple) = self
            .verify_split_and_return_tuples::<R, Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                rng,
                rmc_0,
            )?;

        handle_verification_tuples(even_tuple, odd_tuple, account_tree_params, rmc)
    }

    pub fn verify_split_and_return_tuples<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
    ) -> Result<(VerificationTuple<Affine<G0>>, VerificationTuple<Affine<G1>>)> {
        let (mut even_verifier, odd_verifier) = self
            .partial
            .challenge_contribution::<Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key.clone(),
            )?;

        let challenge_h_v = even_verifier
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        let ledger_nonce_v = make_ledger_nonce(&challenge_h_v, nonce)?;

        self.auth_proof.verify(
            pk,
            &ledger_nonce_v,
            &DeviceTxnType::FeeAccountTopup {
                asset_id,
                amount: increase_bal_by,
            },
            &account_comm_key.sk_gen(),
            rmc.as_deref_mut(),
        )?;

        let challenge_h_final_v: F0 =
            append_auth_proof_and_get_challenge(&self.auth_proof, even_verifier.transcript())?;

        self.partial
            .verify_with_challenge::<Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                account_tree_params,
                account_comm_key,
                &challenge_h_final_v,
                rmc,
                None,
            )?;

        let r1cs =
            self.partial.r1cs_proof.as_ref().ok_or_else(|| {
                Error::ProofVerificationError("R1CS proof is missing".to_string())
            })?;

        get_verification_tuples_with_rng(
            even_verifier,
            odd_verifier,
            &r1cs.even_proof,
            &r1cs.odd_proof,
            rng,
        )
    }

    pub fn verify<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<(
            &mut RandomizedMultChecker<Affine<G0>>,
            &mut RandomizedMultChecker<Affine<G1>>,
        )>,
    ) -> Result<()> {
        let rmc_0 = match rmc.as_mut() {
            Some((rmc_0, _)) => Some(&mut **rmc_0),
            None => None,
        };

        let (even_tuple, odd_tuple) = self
            .verify_and_return_tuples::<R, Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                rng,
                rmc_0,
            )?;

        handle_verification_tuples(even_tuple, odd_tuple, account_tree_params, rmc)
    }

    /// Verifies the proof except for final Bulletproof verification
    pub fn verify_and_return_tuples<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
    ) -> Result<(VerificationTuple<Affine<G0>>, VerificationTuple<Affine<G1>>)> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_verifier = Verifier::<_, Affine<G0>>::new(even_transcript);
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_verifier = Verifier::<_, Affine<G1>>::new(odd_transcript);
        self.verify_sigma_protocols_and_enforce_constraints::<Parameters0, Parameters1>(
            pk,
            asset_id,
            increase_bal_by,
            updated_account_commitment,
            nullifier,
            root,
            nonce,
            account_tree_params,
            account_comm_key,
            &mut even_verifier,
            &mut odd_verifier,
            rmc,
        )?;
        let r1cs_proof =
            self.partial.r1cs_proof.as_ref().ok_or_else(|| {
                Error::ProofVerificationError("R1CS proof is missing".to_string())
            })?;

        get_verification_tuples_with_rng(
            even_verifier,
            odd_verifier,
            &r1cs_proof.even_proof,
            &r1cs_proof.odd_proof,
            rng,
        )
    }

    pub fn verify_sigma_protocols_and_enforce_constraints<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        pk: Affine<G0>,
        asset_id: AssetId,
        increase_bal_by: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        even_verifier: &mut Verifier<MerlinTranscript, Affine<G0>>,
        odd_verifier: &mut Verifier<MerlinTranscript, Affine<G1>>,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
    ) -> Result<()> {
        let pk_gen = account_comm_key.sk_gen();

        // Partial challenge contribution: re-rand gadget, public inputs, partial T-values, BP
        let (acc_old, acc_new) = self
            .partial
            .challenge_contribution_with_verifier::<Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key.clone(),
                even_verifier,
                odd_verifier,
            )?;

        // Auth challenge contribution + challenge derivation
        let mut transcript = even_verifier.transcript();
        self.auth_proof
            .challenge_contribution(&pk, &pk_gen, &mut transcript)?;
        let challenge = transcript.challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        // Verify partial sigma protocols
        self.partial
            .verify_with_challenge::<Parameters0, Parameters1>(
                pk,
                asset_id,
                increase_bal_by,
                updated_account_commitment,
                nullifier,
                account_tree_params,
                account_comm_key,
                &challenge,
                rmc.as_mut().map(|r| &mut **r),
                Some((acc_old, acc_new)),
            )?;

        // Verify auth sigma protocol
        self.auth_proof
            .verify_given_challenge(&pk, &pk_gen, &challenge, None)?;

        Ok(())
    }
}

/// Proves correctness of both full account commitments, i.e. including secret key
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct AccountCommitmentsProof<G: SWCurveConfig + Clone + Copy> {
    /// Response for proving knowledge of re-randomized leaf using Schnorr protocol (step 3 of
    /// Schnorr). Carries the commitment to randomness `t` from step 1.
    pub resp_acc_old: SchnorrResponse<Affine<G>>,
    /// Response for proving knowledge of new account commitment using Schnorr protocol (step 3
    /// of Schnorr). Carries the commitment to randomness `t` from step 1.
    pub resp_acc_new: PartialSchnorrResponse<Affine<G>>,
}

/// Proves correctness of both account commitments but without secret key
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct AccountCommitmentsWithoutSkProof<G: SWCurveConfig + Clone + Copy> {
    /// Response for proving knowledge of re-randomized leaf using Schnorr protocol (step 3 of
    /// Schnorr). Carries the commitment to randomness `t` from step 1.
    pub resp_acc_old: SchnorrResponse<Affine<G>>,
    /// Response for proving knowledge of new account commitment using Schnorr protocol (step 3
    /// of Schnorr). Carries the commitment to randomness `t` from step 1.
    pub resp_acc_new: PartialSchnorrResponse<Affine<G>>,
}

impl<G: SWCurveConfig + Clone + Copy> AccountCommitmentsWithoutSkProof<G> {
    /// Verify account commitment Schnorr proofs (without sk).
    pub fn verify_with_challenge(
        &self,
        y_old: Affine<G>,
        y_new: Affine<G>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G>>,
        blinding_gen: Affine<G>,
        challenge: &G::ScalarField,
        rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
    ) -> Result<()> {
        verify_acc_comm(
            &self.resp_acc_old,
            &self.resp_acc_new,
            y_old,
            y_new,
            account_comm_key,
            blinding_gen,
            None,
            false,
            challenge,
            rmc,
        )
    }
}

/// Host's part of `AccountCommitmentsSplitProof`. The new commitment also opens the host's share
/// `w` of the `B_blinding` term, and `resp_rand_new_comm_anchor` proves
/// `-rand_new_comm_anchor = anchor_gen * w` with the response for `w`.
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct AccountCommitmentsSplitHostProof<G: SWCurveConfig + Clone + Copy> {
    /// Response for proving knowledge of re-randomized leaf using Schnorr protocol (step 3 of
    /// Schnorr). Carries the commitment to randomness `t` from step 1.
    pub resp_acc_old: SchnorrResponse<Affine<G>>,
    /// Response for proving knowledge of new account commitment using Schnorr protocol (step 3
    /// of Schnorr). Carries the commitment to randomness `t` from step 1.
    pub resp_acc_new: PartialSchnorrResponse<Affine<G>>,
    pub resp_rand_new_comm_anchor: PartialPokDiscreteLog<Affine<G>>,
}

impl<G: SWCurveConfig + Clone + Copy> AccountCommitmentsSplitHostProof<G> {
    /// Verify the host's account commitment Schnorr proofs and its anchor proof.
    pub fn verify_with_challenge(
        &self,
        y_old: Affine<G>,
        y_new: Affine<G>,
        rand_new_comm_anchor: Affine<G>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G>>,
        blinding_gen: Affine<G>,
        anchor_gen: Affine<G>,
        challenge: &G::ScalarField,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
    ) -> Result<()> {
        verify_acc_comm(
            &self.resp_acc_old,
            &self.resp_acc_new,
            y_old,
            y_new,
            account_comm_key,
            blinding_gen,
            Some(blinding_gen),
            false,
            challenge,
            rmc.as_deref_mut(),
        )?;
        verify_host_rand_new_comm_anchor(
            &self.resp_rand_new_comm_anchor,
            rand_new_comm_anchor,
            anchor_gen,
            challenge,
            self.resp_acc_new.get_response(5)?,
            rmc,
        )
    }
}

/// Proves correctness of both account commitments when secret key is not known to the host
/// Used for workflows W2 and W3
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct AccountCommitmentsSplitProof<G: SWCurveConfig + Clone + Copy> {
    /// Proves knowledge of secret key in account commitments
    pub auth_proof: AuthProofFeePayment<Affine<G>>,
    /// Proves knowledge of values other than secret key in account commitments
    pub host_proof: AccountCommitmentsSplitHostProof<G>,
}

#[derive(Clone, Debug, Zeroize, ZeroizeOnDrop)]
pub struct AccountCommitmentsWithoutSkProtocol<G: SWCurveConfig + Clone + Copy> {
    pub t_acc_old: SchnorrCommitment<Affine<G>>,
    pub t_acc_new: SchnorrCommitment<Affine<G>>,
    /// Blindings shared with the partial protocol and the BP randomness relations
    pub blindings: AccCommBlindings<G::ScalarField>,
    /// Blinding of the host's `B_blinding` share in the new commitment (shared with the host anchor proof)
    pub new_rerandomization_blinding: Option<G::ScalarField>,
}

impl<G: SWCurveConfig + Clone + Copy> AccountCommitmentsWithoutSkProtocol<G> {
    /// Creates all blindings internally. Shared blindings can be read from the struct and passed
    /// to the partial protocol and to the BP randomness relations T-values. When
    /// `new_blinding_gen` is `Some`, the new commitment also has the host's share of a term on it.
    pub fn init<R: CryptoRngCore>(
        rng: &mut R,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G>>,
        blinding_gen: Affine<G>,
        new_blinding_gen: Option<Affine<G>>,
    ) -> Self {
        let (t_acc_old, t_acc_new, blindings, new_rerandomization_blinding) = init_acc_comm(
            rng,
            account_comm_key,
            blinding_gen,
            None,
            None,
            new_blinding_gen,
        );

        Self {
            t_acc_old,
            t_acc_new,
            blindings,
            new_rerandomization_blinding,
        }
    }

    /// Generate the host's portion of the split proof.
    /// Witnesses for old: `[new_balance, old_rho, initial_rho, old_randomness, initial_randomness, host_rerandomization]`;
    /// for new: `rho` at index 1, `initial_rho` at index 2, randomness at index 3,
    /// `initial_randomness` at index 4 and `host_new_rerandomization` at index 5 when present
    /// (balance at 0 shared from old).
    pub fn gen_proof(
        self,
        challenge: &G::ScalarField,
        new_balance: G::ScalarField,
        old_rho: G::ScalarField,
        initial_rho: G::ScalarField,
        old_randomness: G::ScalarField,
        initial_randomness: G::ScalarField,
        host_rerandomization: G::ScalarField,
        new_rho: G::ScalarField,
        new_randomness: G::ScalarField,
        host_new_rerandomization: Option<G::ScalarField>,
    ) -> Result<AccountCommitmentsWithoutSkProof<G>> {
        let (resp_acc_old, resp_acc_new) = resp_acc_comm(
            &self.t_acc_old,
            &self.t_acc_new,
            challenge,
            None,
            new_balance,
            old_rho,
            initial_rho,
            old_randomness,
            initial_randomness,
            host_rerandomization,
            new_rho,
            new_randomness,
            host_new_rerandomization,
        )?;
        Ok(AccountCommitmentsWithoutSkProof {
            resp_acc_old,
            resp_acc_new,
        })
    }
}

/// When all values in commitment including secret key are known to host (solo)
#[derive(Clone, Debug)]
pub struct AccountCommitmentsProtocol<G: SWCurveConfig + Clone + Copy> {
    pub t_acc_old: SchnorrCommitment<Affine<G>>,
    pub t_acc_new: SchnorrCommitment<Affine<G>>,
    /// Blindings stored so caller can pass shared ones to partial protocol
    pub sk_blinding: G::ScalarField,
    /// Blindings shared with the partial protocol and the BP randomness relations
    pub blindings: AccCommBlindings<G::ScalarField>,
}

impl<G: SWCurveConfig + Clone + Copy> AccountCommitmentsProtocol<G> {
    pub fn init<R: CryptoRngCore>(
        rng: &mut R,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G>>,
        blinding_gen: Affine<G>,
    ) -> Self {
        let sk_blinding = G::ScalarField::rand(rng);
        let new_randomness_blinding = G::ScalarField::rand(rng);
        let (t_acc_old, t_acc_new, blindings, _) = init_acc_comm(
            rng,
            account_comm_key,
            blinding_gen,
            Some(sk_blinding),
            Some(new_randomness_blinding),
            None,
        );

        Self {
            t_acc_old,
            t_acc_new,
            sk_blinding,
            blindings,
        }
    }

    pub fn challenge_contribution(&self, transcript: &mut MerlinTranscript) -> Result<()> {
        self.t_acc_old
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_OLD_WITH_SK, transcript)?;
        self.t_acc_new
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_NEW_WITH_SK, transcript)?;
        Ok(())
    }

    pub fn gen_proof(
        self,
        challenge: &G::ScalarField,
        sk: G::ScalarField,
        new_balance: G::ScalarField,
        old_rho: G::ScalarField,
        initial_rho: G::ScalarField,
        old_randomness: G::ScalarField,
        initial_randomness: G::ScalarField,
        rerandomization: G::ScalarField,
        new_rho: G::ScalarField,
        new_randomness: G::ScalarField,
    ) -> Result<AccountCommitmentsProof<G>> {
        let (resp_acc_old, resp_acc_new) = resp_acc_comm(
            &self.t_acc_old,
            &self.t_acc_new,
            challenge,
            Some(sk),
            new_balance,
            old_rho,
            initial_rho,
            old_randomness,
            initial_randomness,
            rerandomization,
            new_rho,
            new_randomness,
            None,
        )?;
        Ok(AccountCommitmentsProof {
            resp_acc_old,
            resp_acc_new,
        })
    }
}

impl<G: SWCurveConfig + Clone + Copy> AccountCommitmentsProof<G> {
    pub fn challenge_contribution(&self, transcript: &mut MerlinTranscript) -> Result<()> {
        self.resp_acc_old
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_OLD_WITH_SK, transcript)?;
        self.resp_acc_new
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_NEW_WITH_SK, transcript)?;
        Ok(())
    }

    /// Verify account commitment Schnorr proofs (with sk).
    pub fn verify_with_challenge(
        &self,
        y_old: Affine<G>,
        y_new: Affine<G>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G>>,
        blinding_gen: Affine<G>,
        challenge: &G::ScalarField,
        rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
    ) -> Result<()> {
        verify_acc_comm(
            &self.resp_acc_old,
            &self.resp_acc_new,
            y_old,
            y_new,
            account_comm_key,
            blinding_gen,
            None,
            true,
            challenge,
            rmc,
        )
    }
}

#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct FeePaymentWithoutCommitmentsProof<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: SWCurveConfig<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: SWCurveConfig<ScalarField = F1, BaseField = F0> + Clone + Copy,
> {
    /// This contains the old account state, but re-randomized (as re-randomized leaf)
    pub re_randomized_path: SelectAndRerandomizePathWithDivisorComms<L, G0, G1>,
    /// Commitment to `[initial_rho, rho_old, rho_new, initial_randomness, randomness_old, randomness_new]`
    /// used by the BP relation `rho_new = rho_old * initial_rho` and the analogous randomness relation
    pub comm_bp_randomness_relations: Affine<G0>,
    /// Responses for the BP randomness-relations Schnorr proof. Only contains the response for
    /// `comm_bp_randomness_relations`' blinding; the others are shared with the account commitment
    /// (and, in the split flow, auth) proofs.
    pub resp_bp_randomness_relations: PartialSchnorrResponse<Affine<G0>>,
    /// Commitment to randomness and response for proving correctness of nullifier using Schnorr protocol (step 1 and 3 of Schnorr)
    pub resp_null: PartialPokDiscreteLog<Affine<G0>>,
    pub comm_new_bal: Affine<G0>,
    pub resp_bp: Partial2PokPedersenCommitment<Affine<G0>>,
    pub r1cs_proof: Option<BPProof<G0, G1>>,
}

#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct FeePaymentProof<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: SWCurveConfig<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: SWCurveConfig<ScalarField = F1, BaseField = F0> + Clone + Copy,
> {
    pub partial: FeePaymentWithoutCommitmentsProof<L, F0, F1, G0, G1>,
    pub commitment_proof: AccountCommitmentsProof<G0>,
}

#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct FeePaymentSplitProof<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: SWCurveConfig<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: SWCurveConfig<ScalarField = F1, BaseField = F0> + Clone + Copy,
> {
    pub partial: FeePaymentWithoutCommitmentsProof<L, F0, F1, G0, G1>,
    pub commitment_proof: AccountCommitmentsSplitProof<G0>,
}

pub struct FeePaymentWithoutCommitmentsProtocol<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> {
    pub t_null: PokDiscreteLogProtocol<Affine<G0>>,
    pub t_bp: PokPedersenCommitmentProtocol<Affine<G0>>,
    pub bp_randomness_relations: FeeRandomnessRelationsProtocol<Affine<G0>>,
    pub re_randomized_path: SelectAndRerandomizePathWithDivisorComms<L, G0, G1>,
    pub rerandomization: F0,
    pub comm_new_bal: Affine<G0>,
    pub old_account_state: FeeAccountState<Affine<G0>>,
    pub new_account_state: FeeAccountState<Affine<G0>>,
}

#[cfg_attr(
    all(test, feature = "nightly_mocking_tests"),
    mocktopus::macros::mockable
)]
impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeePaymentWithoutCommitmentsProtocol<L, F0, F1, G0, G1>
{
    /// Calls `init_with_given_prover`, derives the challenge, generates the partial proof and the R1CS proof.
    /// Returns `(partial_with_r1cs, nullifier, challenge_h)`.
    pub fn new<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
        CK: AccountCommitmentKeyTrait<Affine<G0>>,
    >(
        rng: &mut R,
        fee_amount: Balance,
        account: FeeAccountState<Affine<G0>>,
        updated_account: FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: CK,
    ) -> Result<(
        FeePaymentWithoutCommitmentsProof<L, F0, F1, G0, G1>,
        Affine<G0>,
        F0,
    )> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_prover = Prover::new(
            &account_tree_params.even_parameters.sl_params.pc_gens(),
            even_transcript,
        );
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_prover = Prover::new(
            &account_tree_params.odd_parameters.sl_params.pc_gens(),
            odd_transcript,
        );

        let acc_comm_blindings = AccCommBlindings {
            new_balance_blinding: F0::rand(rng),
            old_rho_blinding: F0::rand(rng),
            new_rho_blinding: F0::rand(rng),
            initial_rho_blinding: F0::rand(rng),
            old_randomness_blinding: F0::rand(rng),
            new_randomness_blinding: F0::rand(rng),
            initial_randomness_blinding: F0::rand(rng),
        };

        let (proto, nullifier) = Self::init_with_given_prover::<_, Parameters0, Parameters1, _>(
            rng,
            fee_amount,
            account,
            updated_account,
            updated_account_commitment,
            leaf_path,
            root,
            nonce,
            account_tree_params,
            account_comm_key,
            &acc_comm_blindings,
            &mut even_prover,
            &mut odd_prover,
        )?;

        let challenge_h = even_prover
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);
        let mut partial = proto.gen_proof(&challenge_h)?;

        let (even_proof, odd_proof) = prove_with_rng(
            even_prover,
            odd_prover,
            &account_tree_params.even_parameters.bp_gens(),
            &account_tree_params.odd_parameters.bp_gens(),
            rng,
        )?;
        partial.r1cs_proof = Some(BPProof {
            even_proof,
            odd_proof,
        });

        Ok((partial, nullifier, challenge_h))
    }

    /// `acc_comm_blindings` come from the account commitment Schnorr protocol created by the caller
    /// and are shared so the corresponding responses match during verification.
    pub fn init_with_given_prover<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
        CK: AccountCommitmentKeyTrait<Affine<G0>>,
    >(
        rng: &mut R,
        fee_amount: Balance,
        account: FeeAccountState<Affine<G0>>,
        updated_account: FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: CK,
        acc_comm_blindings: &AccCommBlindings<F0>,
        even_prover: &mut Prover<MerlinTranscript, Affine<G0>>,
        odd_prover: &mut Prover<MerlinTranscript, Affine<G1>>,
    ) -> Result<(Self, Affine<G0>)> {
        ensure_non_zero_amount(fee_amount)?;
        ensure_same_accounts_without_sk(&account, &updated_account, true)?;
        #[cfg(not(feature = "ignore_prover_input_sanitation"))]
        leaf_path.check_height_for_root(root)?;

        let (re_randomized_path, rerandomization) = leaf_path
            .select_and_rerandomize_prover_gadget_new::<_, Parameters0, Parameters1>(
                even_prover,
                odd_prover,
                account_tree_params,
                rng,
                None,
            )?;

        let mut transcript = even_prover.transcript();

        add_to_transcript!(
            transcript,
            ROOT_LABEL,
            root,
            RE_RANDOMIZED_PATH_LABEL,
            re_randomized_path,
            NONCE_LABEL,
            nonce,
            ASSET_ID_LABEL,
            account.asset_id(),
            FEE_AMOUNT_LABEL,
            fee_amount,
            UPDATED_ACCOUNT_COMMITMENT_LABEL,
            updated_account_commitment
        );

        // Need to prove that:
        // 1. nullifier is correctly formed
        // 2. Old balance = new balance + fee_amount
        // 3. Range proof on new balance

        let nullifier_gen = account_comm_key.current_rho_gen();
        let nullifier = account.nullifier(&account_comm_key);

        // Schnorr commitment for proving correctness of nullifier.
        // Uses old_rho_blinding shared with the account commitment proof so the rho response matches.
        let t_null = Self::nullifier_proto(
            account.rho(),
            acc_comm_blindings.old_rho_blinding,
            &nullifier_gen,
        );

        t_null.challenge_contribution(
            &nullifier_gen,
            &nullifier,
            dst::FEE_NULLIFIER,
            &mut transcript,
        )?;

        // Drop reference to borrow even_prover below
        let _ = transcript;

        // Create the BP commitment enforcing `rho_new = rho_old * initial_rho` and
        // `randomness_new = randomness_old * initial_randomness`, using the account
        // commitment blindings so the responses can be shared at verification.
        let bp_randomness_relations = init_bp_randomness_relations::<_, G0>(
            rng,
            &account,
            &updated_account,
            acc_comm_blindings,
            even_prover,
            &account_tree_params.even_parameters.sl_params.pc_gens(),
            &account_tree_params.even_parameters.bp_gens(),
        );
        {
            let mut transcript = even_prover.transcript();
            bp_randomness_relations
                .t_bp
                .challenge_contribution(dst::BP_RANDOMNESS_RELATIONS, &mut transcript)?;
        }

        let (b, b_blinding) = (
            &account_tree_params.even_parameters.sl_params.pc_gens().B,
            &account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
        );

        let (comm_new_bal, t_bp) = Self::enforce_range_and_init_proto(
            rng,
            updated_account.balance(),
            acc_comm_blindings.new_balance_blinding,
            even_prover,
            b,
            b_blinding,
        )?;

        let mut transcript = even_prover.transcript();

        t_bp.challenge_contribution(
            b,
            b_blinding,
            &comm_new_bal,
            dst::FEE_BP_BALANCE,
            &mut transcript,
        )?;

        Ok((
            Self {
                t_null,
                t_bp,
                bp_randomness_relations,
                re_randomized_path,
                comm_new_bal,
                rerandomization,
                old_account_state: account,
                new_account_state: updated_account,
            },
            nullifier,
        ))
    }

    pub fn gen_proof(
        self,
        challenge: &F0,
    ) -> Result<FeePaymentWithoutCommitmentsProof<L, F0, F1, G0, G1>> {
        let resp_null = self.t_null.gen_partial_proof();

        // Response for witness will already be generated in sigma protocol for the new account commitment
        let resp_bp = self.t_bp.gen_partial2_proof(challenge);

        let mut comm_bp_blinding = self.bp_randomness_relations.comm_blinding;
        let comm_bp_randomness_relations = self.bp_randomness_relations.comm;
        let resp_bp_randomness_relations = self
            .bp_randomness_relations
            .t_bp
            .partial_response(BTreeMap::from([(0, comm_bp_blinding)]), challenge)?;
        comm_bp_blinding.zeroize();

        Ok(FeePaymentWithoutCommitmentsProof {
            re_randomized_path: self.re_randomized_path,
            comm_bp_randomness_relations,
            resp_bp_randomness_relations,
            resp_null,
            resp_bp,
            r1cs_proof: None,
            comm_new_bal: self.comm_new_bal,
        })
    }

    fn nullifier_proto(
        rho: F0,
        rho_blinding: F0,
        nullifier_gen: &Affine<G0>,
    ) -> PokDiscreteLogProtocol<Affine<G0>> {
        PokDiscreteLogProtocol::init(rho, rho_blinding, nullifier_gen)
    }

    fn enforce_range_and_init_proto<R: CryptoRngCore>(
        rng: &mut R,
        balance: Balance,
        new_balance_blinding: F0,
        even_prover: &mut Prover<MerlinTranscript, Affine<G0>>,
        b: &Affine<G0>,
        b_blinding: &Affine<G0>,
    ) -> Result<(Affine<G0>, PokPedersenCommitmentProtocol<Affine<G0>>)> {
        // Range proof on new balance to ensure it's non-negative. We need the range proof even when the fee_amount is public
        // since the balance has be in a given range.
        let mut new_balance = F0::from(balance);
        let mut comm_bp_blinding = F0::rand(rng);
        let (comm_new_bal, new_bal_var) = even_prover.commit(new_balance, comm_bp_blinding);
        range_proof(
            even_prover,
            new_bal_var.into(),
            Some(balance as u128),
            FEE_BALANCE_BITS.into(),
        )?;

        // Sigma protocol linking the BP commitment to the balance in the account commitment.
        // Uses new_balance_blinding shared with the account commitment proof so the balance response matches.
        let t_bp = PokPedersenCommitmentProtocol::init(
            new_balance,
            new_balance_blinding,
            b,
            comm_bp_blinding,
            F0::rand(rng),
            b_blinding,
        );

        new_balance.zeroize();
        comm_bp_blinding.zeroize();
        Ok((comm_new_bal, t_bp))
    }
}

impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeePaymentWithoutCommitmentsProof<L, F0, F1, G0, G1>
{
    pub fn challenge_contribution_with_verifier<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        even_verifier: &mut Verifier<MerlinTranscript, Affine<G0>>,
        odd_verifier: &mut Verifier<MerlinTranscript, Affine<G1>>,
    ) -> Result<()> {
        if fee_amount == 0 {
            return Err(Error::ZeroAmount);
        }
        if nullifier.is_zero() {
            return Err(Error::PointAtIdentity);
        }
        self.re_randomized_path
            .select_and_rerandomize_verifier_gadget::<Parameters0, Parameters1>(
                root,
                even_verifier,
                odd_verifier,
                account_tree_params,
            )?;

        let mut transcript = even_verifier.transcript();

        add_to_transcript!(
            transcript,
            ROOT_LABEL,
            root,
            RE_RANDOMIZED_PATH_LABEL,
            self.re_randomized_path,
            NONCE_LABEL,
            nonce,
            ASSET_ID_LABEL,
            asset_id,
            FEE_AMOUNT_LABEL,
            fee_amount,
            UPDATED_ACCOUNT_COMMITMENT_LABEL,
            updated_account_commitment
        );

        let nullifier_gen = account_comm_key.current_rho_gen();

        self.resp_null.challenge_contribution(
            &nullifier_gen,
            &nullifier,
            dst::FEE_NULLIFIER,
            &mut transcript,
        )?;

        // Drop reference to borrow even_verifier below
        let _ = transcript;

        // Enforce the randomness relations `rho_new = rho_old * initial_rho` and
        // `randomness_new = randomness_old * initial_randomness`, and absorb the BP T-value.
        let mut bp_vars = even_verifier.commit_vec(6, self.comm_bp_randomness_relations);
        enforce_constraints_for_randomness_relations(even_verifier, &mut bp_vars);
        {
            let mut transcript = even_verifier.transcript();
            self.resp_bp_randomness_relations
                .challenge_contribution(dst::BP_RANDOMNESS_RELATIONS, &mut transcript)?;
        }

        let new_bal_var = even_verifier.commit(self.comm_new_bal);

        range_proof(
            even_verifier,
            new_bal_var.into(),
            None,
            FEE_BALANCE_BITS.into(),
        )?;

        let mut transcript = even_verifier.transcript();

        self.resp_bp.challenge_contribution(
            &account_tree_params.even_parameters.sl_params.pc_gens().B,
            &account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
            &self.comm_new_bal,
            dst::FEE_BP_BALANCE,
            &mut transcript,
        )?;

        Ok(())
    }

    /// Verify the partial proof's sigma protocols. The responses for the shared witnesses
    /// (`balance`, `rho`, `initial_rho`, `randomness`, `initial_randomness` and, when `has_sk`,
    /// `sk`) come from the account commitment proof (and the auth proof in the split flow).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_given_challenge<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        nullifier: Affine<G0>,
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        challenge: &F0,
        resp_acc_old: &SchnorrResponse<Affine<G0>>,
        resp_acc_new: &PartialSchnorrResponse<Affine<G0>>,
        has_sk: bool,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
    ) -> Result<()> {
        let offset = if has_sk { 1usize } else { 0 };
        let expected_old = 6 + offset;
        if resp_acc_old.len() != expected_old {
            return Err(Error::DifferentNumberOfResponsesForSigmaProtocol(
                expected_old,
                resp_acc_old.len(),
            ));
        }
        // The split new commitment also opens the host's `B_blinding` share.
        let expected_new = if has_sk { 2 } else { 3 };
        if resp_acc_new.responses.len() != expected_new {
            return Err(Error::DifferentNumberOfResponsesForSigmaProtocol(
                expected_new,
                resp_acc_new.responses.len(),
            ));
        }

        let nullifier_gen = account_comm_key.current_rho_gen();
        // rho in nullifier matches the rho in the old account commitment
        verify_or_rmc_2!(
            rmc,
            self.resp_null,
            "Nullifier verification failed",
            nullifier,
            nullifier_gen,
            challenge,
            &resp_acc_old.0[offset + 1],
        );
        // balance in BP commitment matches the balance in the account commitment
        verify_or_rmc_3!(
            rmc,
            self.resp_bp,
            "Sigma protocol for Bulletproof commitment failed",
            self.comm_new_bal,
            account_tree_params.even_parameters.sl_params.pc_gens().B,
            account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
            challenge,
            &resp_acc_old.0[offset],
        );

        // The BP randomness-relations proof shares its witness responses with the account
        // commitment proofs. Index mapping:
        // 1 = initial_rho, 2 = rho_old, 3 = rho_new, 4 = initial_randomness,
        // 5 = randomness_old, 6 = randomness_new (0 is the BP commitment blinding).
        let mut missing_resps_bp = BTreeMap::new();
        missing_resps_bp.insert(1, resp_acc_old.0[offset + 2]);
        missing_resps_bp.insert(2, resp_acc_old.0[offset + 1]);
        missing_resps_bp.insert(3, *resp_acc_new.get_response(1 + offset)?);
        missing_resps_bp.insert(4, resp_acc_old.0[offset + 4]);
        missing_resps_bp.insert(5, resp_acc_old.0[offset + 3]);
        missing_resps_bp.insert(6, *resp_acc_new.get_response(3 + offset)?);
        verify_partial_schnorr_resp_or_rmc!(
            rmc,
            self.resp_bp_randomness_relations,
            bp_gens_vec_for_randomness_relations(
                &account_tree_params.even_parameters.sl_params.pc_gens(),
                &account_tree_params.even_parameters.bp_gens(),
            )
            .to_vec(),
            self.comm_bp_randomness_relations,
            challenge,
            missing_resps_bp,
        );
        Ok(())
    }

    pub fn challenge_contribution<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(
        Verifier<MerlinTranscript, Affine<G0>>,
        Verifier<MerlinTranscript, Affine<G1>>,
    )> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_verifier = Verifier::<_, Affine<G0>>::new(even_transcript);
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_verifier = Verifier::<_, Affine<G1>>::new(odd_transcript);
        self.challenge_contribution_with_verifier::<Parameters0, Parameters1>(
            asset_id,
            fee_amount,
            updated_account_commitment,
            nullifier,
            root,
            nonce,
            account_tree_params,
            account_comm_key,
            &mut even_verifier,
            &mut odd_verifier,
        )?;
        Ok((even_verifier, odd_verifier))
    }

    /// Get the re-randomized leaf point (needed by the Ledger for its auth proof).
    pub fn rerandomized_leaf(&self) -> Result<Affine<G0>> {
        let l = self.re_randomized_path.path.get_rerandomized_leaf()?;
        Ok(l)
    }
}

impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeePaymentProof<L, F0, F1, G0, G1>
{
    /// `nonce` is used to tie this fee payment proof to the corresponding txn and the eventual payee (relayer, etc) identity, eg. it can
    /// be constructed as b"<txn id>||<payee id>" and the verifier can ensure that the appropriate `nonce` is used
    pub fn new<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        rng: &mut R,
        fee_amount: Balance,
        sk: G0::ScalarField,
        account: &FeeAccountState<Affine<G0>>,
        updated_account: &FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(Self, Affine<G0>)> {
        ensure_correct_account_state(account, updated_account, fee_amount, true)?;

        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_prover = Prover::new(
            &account_tree_params.even_parameters.sl_params.pc_gens(),
            even_transcript,
        );
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_prover = Prover::new(
            &account_tree_params.odd_parameters.sl_params.pc_gens(),
            odd_transcript,
        );

        // Create account commitment protocol (creates all blindings internally)
        let acc_proto = AccountCommitmentsProtocol::init(
            rng,
            account_comm_key.clone(),
            account_tree_params
                .even_parameters
                .sl_params
                .pc_gens()
                .B_blinding,
        );

        // Write account commitment T-values to transcript first
        let mut transcript = even_prover.transcript();
        acc_proto.challenge_contribution(&mut transcript)?;
        let _ = transcript;

        // Create partial protocol, passing the shared blindings
        let (partial_proto, nullifier) =
            FeePaymentWithoutCommitmentsProtocol::init_with_given_prover::<
                _,
                Parameters0,
                Parameters1,
                _,
            >(
                rng,
                fee_amount,
                account.clone(),
                updated_account.clone(),
                updated_account_commitment,
                leaf_path,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                &acc_proto.blindings,
                &mut even_prover,
                &mut odd_prover,
            )?;

        let transcript = even_prover.transcript();
        let challenge = transcript.challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        // Generate proofs
        let commitment_proof = acc_proto.gen_proof(
            &challenge,
            sk,
            F0::from(partial_proto.new_account_state.balance),
            partial_proto.old_account_state.rho,
            partial_proto.old_account_state.initial_rho,
            partial_proto.old_account_state.randomness,
            partial_proto.old_account_state.initial_randomness,
            partial_proto.rerandomization,
            partial_proto.new_account_state.rho,
            partial_proto.new_account_state.randomness,
        )?;

        let mut partial = partial_proto.gen_proof(&challenge)?;

        // Finalize Bulletproof (R1CS proof)
        let (even_proof, odd_proof) = prove_with_rng(
            even_prover,
            odd_prover,
            &account_tree_params.even_parameters.bp_gens(),
            &account_tree_params.odd_parameters.bp_gens(),
            rng,
        )?;
        partial.r1cs_proof = Some(BPProof {
            even_proof,
            odd_proof,
        });

        Ok((
            Self {
                partial,
                commitment_proof,
            },
            nullifier,
        ))
    }

    pub fn verify<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<(
            &mut RandomizedMultChecker<Affine<G0>>,
            &mut RandomizedMultChecker<Affine<G1>>,
        )>,
    ) -> Result<()> {
        let rmc_0 = match rmc.as_mut() {
            Some((rmc_0, _)) => Some(&mut **rmc_0),
            None => None,
        };
        let (even_tuple, odd_tuple) = self
            .verify_and_return_tuples::<R, Parameters0, Parameters1>(
                asset_id,
                fee_amount,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                rng,
                rmc_0,
            )?;

        handle_verification_tuples(even_tuple, odd_tuple, account_tree_params, rmc)
    }

    /// Verifies the proof except for Bulletproof final verification
    pub fn verify_and_return_tuples<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
    ) -> Result<(VerificationTuple<Affine<G0>>, VerificationTuple<Affine<G1>>)> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_verifier = Verifier::<_, Affine<G0>>::new(even_transcript);
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_verifier = Verifier::<_, Affine<G1>>::new(odd_transcript);

        // Account commitment T-values first (must match prover transcript order)
        let mut transcript = even_verifier.transcript();
        self.commitment_proof
            .challenge_contribution(&mut transcript)?;
        let _ = transcript;

        // Partial challenge contribution (re-rand path, public inputs, nullifier, BP)
        self.partial
            .challenge_contribution_with_verifier::<Parameters0, Parameters1>(
                asset_id,
                fee_amount,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key.clone(),
                &mut even_verifier,
                &mut odd_verifier,
            )?;

        let transcript = even_verifier.transcript();
        let challenge = transcript.challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        // Verify partial sigma protocols (nullifier, BP balance, BP randomness relations).
        // In the solo proof: sk is at index 0, balance at 1, rho at 2.
        let expected_len = 7;
        if self.commitment_proof.resp_acc_old.len() != expected_len {
            return Err(Error::ProofVerificationError(format!(
                "Invalid resp_acc_old length. Expected {}, got {}",
                expected_len,
                self.commitment_proof.resp_acc_old.len()
            )));
        }

        self.partial
            .verify_with_given_challenge::<Parameters0, Parameters1>(
                nullifier,
                account_tree_params,
                account_comm_key.clone(),
                &challenge,
                &self.commitment_proof.resp_acc_old,
                &self.commitment_proof.resp_acc_new,
                true,
                rmc.as_mut().map(|r| &mut **r),
            )?;

        // Verify account commitment Schnorr proofs
        let asset_id_comm = (account_comm_key.asset_id_gen() * F0::from(asset_id)).into_affine();
        let fee_amount_f = F0::from(fee_amount);

        // Old re-randomized leaf minus public terms and fee_amount offset.
        // This gives: sk_gen*sk + balance_gen*new_balance + current_rho_gen*old_rho + current_randomness_gen*old_randomness + B_blinding*rerandomization
        let y_old = self
            .partial
            .re_randomized_path
            .path
            .get_rerandomized_leaf()?
            .into_group()
            - asset_id_comm
            - (account_comm_key.balance_gen() * fee_amount_f);
        let y_old_affine = y_old.into_affine();

        // New account commitment minus public terms.
        // This gives: sk_gen*sk + balance_gen*new_balance + current_rho_gen*new_rho + current_randomness_gen*new_randomness
        let y_new = updated_account_commitment.0.into_group() - asset_id_comm;
        let y_new_affine = y_new.into_affine();

        let b_blinding = account_tree_params
            .even_parameters
            .sl_params
            .pc_gens()
            .B_blinding;

        self.commitment_proof.verify_with_challenge(
            y_old_affine,
            y_new_affine,
            account_comm_key,
            b_blinding,
            &challenge,
            rmc.as_mut().map(|r| &mut **r),
        )?;

        // Verify R1CS proof
        let r1cs_proof =
            self.partial.r1cs_proof.as_ref().ok_or_else(|| {
                Error::ProofVerificationError("R1CS proof is missing".to_string())
            })?;

        get_verification_tuples_with_rng(
            even_verifier,
            odd_verifier,
            &r1cs_proof.even_proof,
            &r1cs_proof.odd_proof,
            rng,
        )
    }
}

// The split proof for fee payment is different since public key is not revealed here. So device proves knowledge of secret key in a
// blinded public key which is part of the account commitment. See docs on AuthProofFeePayment

/// Protocol state for the host side of the split (W2/W3) fee payment flow.
/// Created by `init` (which derives the challenge), consumed by `gen_proof`.
pub struct FeePaymentSplitProtocol<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> {
    acc_host: AccountCommitmentsWithoutSkProtocol<G0>,
    without_comm: FeePaymentWithoutCommitmentsProtocol<L, F0, F1, G0, G1>,
    host_rerandomization: F0,
    /// Host's `B_blinding` share in the new account commitment, `-auth_new_randomness`
    host_new_rerandomization: F0,
    /// For proving `-rand_new_comm_anchor = anchor_gen * host_new_rerandomization`
    t_rand_new_comm_anchor: PokDiscreteLogProtocol<Affine<G0>>,
    /// Ledger's share of the leaf rerandomization scalar
    pub auth_rerandomization: F0,
    /// Ledger's `B_blinding` share in the new account commitment
    pub auth_new_randomness: F0,
    /// `anchor_gen * auth_new_randomness`, published by the Ledger in its auth proof
    pub rand_new_comm_anchor: Affine<G0>,
    /// Challenge derived from the transcript during init
    pub challenge_h: F0,
}

impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeePaymentSplitProtocol<L, F0, F1, G0, G1>
{
    /// Initialize the split protocol: creates account commitment blindings, partial protocol
    /// (curve-tree, nullifier, BP), splits rerandomization/new_randomness into host and Ledger shares,
    /// and derives the challenge from the transcript.
    ///
    /// Returns `(protocol, even_prover, odd_prover, nullifier)`.
    /// The `challenge_h` is accessible via `protocol.challenge_h`.
    pub fn init<
        'a,
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        rng: &mut R,
        fee_amount: Balance,
        account: &FeeAccountState<Affine<G0>>,
        updated_account: &FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &'a SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(
        Self,
        Prover<'a, MerlinTranscript, Affine<G0>>,
        Prover<'a, MerlinTranscript, Affine<G1>>,
        Affine<G0>,
    )> {
        ensure_non_zero_amount(fee_amount)?;
        ensure_same_accounts_without_sk(account, updated_account, true)?;

        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_prover = Prover::new(
            &account_tree_params.even_parameters.sl_params.pc_gens(),
            even_transcript,
        );
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_prover = Prover::new(
            &account_tree_params.odd_parameters.sl_params.pc_gens(),
            odd_transcript,
        );

        let b_blinding = account_tree_params
            .even_parameters
            .sl_params
            .pc_gens()
            .B_blinding;

        let anchor_gen = account_tree_params.even_parameters.sl_params.pc_gens().B;

        // Create host account commitment protocol (creates all blindings internally). The new
        // commitment carries the host's `B_blinding` share, which cancels the Ledger's.
        let acc_host_proto = AccountCommitmentsWithoutSkProtocol::init(
            rng,
            account_comm_key.clone(),
            b_blinding,
            Some(b_blinding),
        );

        // Create partial protocol, passing the shared blindings from acc_host_proto
        let (partial_proto, nullifier) =
            FeePaymentWithoutCommitmentsProtocol::init_with_given_prover::<
                _,
                Parameters0,
                Parameters1,
                _,
            >(
                rng,
                fee_amount,
                account.clone(),
                updated_account.clone(),
                updated_account_commitment,
                leaf_path,
                root,
                nonce,
                account_tree_params,
                account_comm_key.clone(),
                &acc_host_proto.blindings,
                &mut even_prover,
                &mut odd_prover,
            )?;

        let rerandomization = partial_proto.rerandomization;

        // Split rerandomization: host picks a random share and the Ledger gets the remainder,
        // both opening against `B_blinding` (the auth proof and the host proof).
        let host_rerandomization = F0::rand(rng);
        let auth_rerandomization = rerandomization - host_rerandomization;

        // The host proves the full new randomness, which the BP randomness relations bind. The
        // Ledger blinds `pk` in its share of the new commitment with `B_blinding * auth_new_randomness`
        // and the host's share cancels it.
        let auth_new_randomness = F0::rand(rng);
        let host_new_rerandomization = -auth_new_randomness;
        let (t_rand_new_comm_anchor, rand_new_comm_anchor) =
            init_host_rand_new_comm_anchor_protocol(
                auth_new_randomness,
                acc_host_proto.new_rerandomization_blinding.ok_or_else(|| {
                    Error::ProofGenerationError("Missing host anchor blinding".to_string())
                })?,
                anchor_gen,
            );

        let mut transcript = even_prover.transcript();

        // Write host account commitment T-values and Y-values (host's part of old re-randomized and new account commitments) to transcript

        acc_host_proto
            .t_acc_old
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_OLD_WITHOUT_SK, &mut transcript)?;
        acc_host_proto
            .t_acc_new
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_NEW_WITHOUT_SK, &mut transcript)?;

        // Compute Y-values directly from witnesses: no pk needed
        let acc_old = <Projective<G0> as VariableBaseMSM>::msm_unchecked(
            &acc_old_gens_without_sk(&account_comm_key, b_blinding),
            &[
                F0::from(partial_proto.new_account_state.balance),
                partial_proto.old_account_state.rho,
                partial_proto.old_account_state.initial_rho,
                partial_proto.old_account_state.randomness,
                partial_proto.old_account_state.initial_randomness,
                host_rerandomization,
            ],
        )
        .into_affine();
        let acc_new = <Projective<G0> as VariableBaseMSM>::msm_unchecked(
            &acc_new_gens_split(&account_comm_key, b_blinding),
            &[
                F0::from(partial_proto.new_account_state.balance),
                partial_proto.new_account_state.rho,
                partial_proto.new_account_state.initial_rho,
                partial_proto.new_account_state.randomness,
                partial_proto.new_account_state.initial_randomness,
                host_new_rerandomization,
            ],
        )
        .into_affine();

        transcript.append(b"acc_comm_old", &acc_old);
        transcript.append(b"acc_comm_new", &acc_new);
        host_rand_new_comm_anchor_challenge_contribution(
            &t_rand_new_comm_anchor.t,
            rand_new_comm_anchor,
            &anchor_gen,
            dst::FEE_HOST_ACC_COMM_NEW_ANCHOR,
            &mut transcript,
        )?;

        let challenge_h = transcript.challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);
        Ok((
            Self {
                acc_host: acc_host_proto,
                without_comm: partial_proto,
                host_rerandomization,
                host_new_rerandomization,
                t_rand_new_comm_anchor,
                auth_rerandomization,
                auth_new_randomness,
                rand_new_comm_anchor,
                challenge_h,
            },
            even_prover,
            odd_prover,
            nullifier,
        ))
    }

    /// Get the re-randomized leaf point (needed by the Ledger for its auth proof).
    pub fn rerandomized_leaf(&self) -> Affine<G0> {
        self.without_comm
            .re_randomized_path
            .path
            .get_rerandomized_leaf()
            .expect("rerandomized leaf must be set")
    }

    /// Generate the host's proofs and finalize the Bulletproof.
    /// `challenge` is typically `self.challenge_h` but callers may pass a custom challenge
    /// (e.g. derived after receiving the Ledger's auth proof in a W3 flow).
    /// Returns `(partial_proof, host_commitment_proof)`.
    pub fn gen_proof<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        self,
        challenge: &F0,
        even_prover: Prover<MerlinTranscript, Affine<G0>>,
        odd_prover: Prover<MerlinTranscript, Affine<G1>>,
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        rng: &mut R,
    ) -> Result<(
        FeePaymentWithoutCommitmentsProof<L, F0, F1, G0, G1>,
        AccountCommitmentsSplitHostProof<G0>,
    )> {
        let AccountCommitmentsWithoutSkProof {
            resp_acc_old,
            resp_acc_new,
        } = self.acc_host.gen_proof(
            challenge,
            F0::from(self.without_comm.new_account_state.balance),
            self.without_comm.old_account_state.rho,
            self.without_comm.old_account_state.initial_rho,
            self.without_comm.old_account_state.randomness,
            self.without_comm.old_account_state.initial_randomness,
            self.host_rerandomization,
            self.without_comm.new_account_state.rho,
            self.without_comm.new_account_state.randomness,
            Some(self.host_new_rerandomization),
        )?;
        let host_commitment_proof = AccountCommitmentsSplitHostProof {
            resp_acc_old,
            resp_acc_new,
            resp_rand_new_comm_anchor: self.t_rand_new_comm_anchor.gen_partial_proof(),
        };

        let mut partial = self.without_comm.gen_proof(challenge)?;

        // Finalize Bulletproof
        let (even_proof, odd_proof) = prove_with_rng(
            even_prover,
            odd_prover,
            &account_tree_params.even_parameters.bp_gens(),
            &account_tree_params.odd_parameters.bp_gens(),
            rng,
        )?;
        partial.r1cs_proof = Some(BPProof {
            even_proof,
            odd_proof,
        });

        Ok((partial, host_commitment_proof))
    }

    /// runs `init`, immediately derives the challenge (`challenge_h` stored in
    /// `protocol.challenge_h`), calls `gen_proof`, and returns all data the caller needs to
    /// build `AuthProofFeePayment`.
    ///
    /// Returns `(partial, host_commitment_proof, auth_rerandomization, auth_new_randomness, nullifier)`.
    pub fn new<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        rng: &mut R,
        fee_amount: Balance,
        account: &FeeAccountState<Affine<G0>>,
        updated_account: &FeeAccountState<Affine<G0>>,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        leaf_path: CurveTreeWitnessPath<L, G0, G1>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(
        FeePaymentWithoutCommitmentsProof<L, F0, F1, G0, G1>,
        AccountCommitmentsSplitHostProof<G0>,
        F0,
        F0,
        Affine<G0>,
    )> {
        let (protocol, even_prover, odd_prover, nullifier) =
            Self::init::<_, Parameters0, Parameters1>(
                rng,
                fee_amount,
                account,
                updated_account,
                updated_account_commitment,
                leaf_path,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
            )?;

        let challenge_h = protocol.challenge_h;
        let auth_rerandomization = protocol.auth_rerandomization;
        let auth_new_randomness = protocol.auth_new_randomness;

        let (partial, host_commitment_proof) = protocol.gen_proof::<_, Parameters0, Parameters1>(
            &challenge_h,
            even_prover,
            odd_prover,
            account_tree_params,
            rng,
        )?;

        Ok((
            partial,
            host_commitment_proof,
            auth_rerandomization,
            auth_new_randomness,
            nullifier,
        ))
    }
}

impl<
    const L: usize,
    F0: PrimeField,
    F1: PrimeField,
    G0: DivisorCurve<ScalarField = F0, BaseField = F1> + Clone + Copy,
    G1: DivisorCurve<ScalarField = F1, BaseField = F0> + Clone + Copy,
> FeePaymentSplitProof<L, F0, F1, G0, G1>
{
    /// Phase 1: Set up verifier transcripts, write challenge contributions (host commitment T-values,
    /// partial re-randomization, public inputs, nullifier, BP), and derive the challenge.
    /// Returns `(even_verifier, odd_verifier, challenge_h)`.
    pub fn challenge_contribution<
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
    ) -> Result<(
        Verifier<MerlinTranscript, Affine<G0>>,
        Verifier<MerlinTranscript, Affine<G1>>,
        F0,
        // (comm_old, comm_new) so the paired verify phase can skip recomputing them.
        Affine<G0>,
        Affine<G0>,
    )> {
        let even_transcript = MerlinTranscript::new(TXN_EVEN_LABEL);
        let mut even_verifier = Verifier::<_, Affine<G0>>::new(even_transcript);
        let odd_transcript = MerlinTranscript::new(TXN_ODD_LABEL);
        let mut odd_verifier = Verifier::<_, Affine<G1>>::new(odd_transcript);

        let (asset_id_gen, balance_gen) = (
            account_comm_key.asset_id_gen(),
            account_comm_key.balance_gen(),
        );

        // Partial challenge contribution (re-rand path, public inputs, nullifier, BP)
        self.partial
            .challenge_contribution_with_verifier::<Parameters0, Parameters1>(
                asset_id,
                fee_amount,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                &mut even_verifier,
                &mut odd_verifier,
            )?;

        let mut transcript = even_verifier.transcript();

        // Write host account commitment T-values and Y-values (host's part of old re-randomized and new account commitments) to transcript
        self.commitment_proof
            .host_proof
            .resp_acc_old
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_OLD_WITHOUT_SK, &mut transcript)?;
        self.commitment_proof
            .host_proof
            .resp_acc_new
            .challenge_contribution(dst::FEE_ACCOUNT_COMM_NEW_WITHOUT_SK, &mut transcript)?;
        let (comm_old, comm_new) = self.old_and_new_host_commitments(
            asset_id,
            fee_amount,
            updated_account_commitment,
            asset_id_gen,
            balance_gen,
        )?;
        transcript.append(b"acc_comm_old", &comm_old);
        transcript.append(b"acc_comm_new", &comm_new);
        host_rand_new_comm_anchor_challenge_contribution(
            &self.commitment_proof.host_proof.resp_rand_new_comm_anchor.t,
            self.commitment_proof.auth_proof.rand_new_comm_anchor,
            &account_tree_params.even_parameters.sl_params.pc_gens().B,
            dst::FEE_HOST_ACC_COMM_NEW_ANCHOR,
            &mut transcript,
        )?;

        let challenge_h = transcript.challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);
        Ok((even_verifier, odd_verifier, challenge_h, comm_old, comm_new))
    }

    pub fn verify_host_and_return_tuples_with_given_challenge<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        challenge: &F0,
        even_verifier: Verifier<MerlinTranscript, Affine<G0>>,
        odd_verifier: Verifier<MerlinTranscript, Affine<G1>>,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
        // `(comm_old, comm_new)` from the paired challenge phase; `None` recomputes them (same values).
        precomputed_host_commitments: Option<(Affine<G0>, Affine<G0>)>,
    ) -> Result<(VerificationTuple<Affine<G0>>, VerificationTuple<Affine<G1>>)> {
        // Verify partial sigma protocols (nullifier, BP balance, BP randomness relations).
        // In the split proof: balance at 0, rho at 1 (no sk).
        let expected_len = 6;
        if self.commitment_proof.host_proof.resp_acc_old.len() != expected_len {
            return Err(Error::ProofVerificationError(format!(
                "Invalid resp_acc_old length. Expected {}, got {}",
                expected_len,
                self.commitment_proof.host_proof.resp_acc_old.len()
            )));
        }

        self.partial
            .verify_with_given_challenge::<Parameters0, Parameters1>(
                nullifier,
                account_tree_params,
                account_comm_key.clone(),
                challenge,
                &self.commitment_proof.host_proof.resp_acc_old,
                &self.commitment_proof.host_proof.resp_acc_new,
                false,
                rmc.as_mut().map(|r| &mut **r),
            )?;

        let b_blinding = account_tree_params
            .even_parameters
            .sl_params
            .pc_gens()
            .B_blinding;

        // Verify host's account commitment Schnorr proofs
        let (y_old_affine, y_new_affine) = match precomputed_host_commitments {
            Some(host_commitments) => host_commitments,
            None => self.old_and_new_host_commitments(
                asset_id,
                fee_amount,
                updated_account_commitment,
                account_comm_key.asset_id_gen(),
                account_comm_key.balance_gen(),
            )?,
        };

        self.commitment_proof.host_proof.verify_with_challenge(
            y_old_affine,
            y_new_affine,
            self.commitment_proof.auth_proof.rand_new_comm_anchor,
            account_comm_key,
            b_blinding,
            account_tree_params.even_parameters.sl_params.pc_gens().B,
            challenge,
            rmc.as_mut().map(|r| &mut **r),
        )?;

        let r1cs_proof =
            self.partial.r1cs_proof.as_ref().ok_or_else(|| {
                Error::ProofVerificationError("R1CS proof is missing".to_string())
            })?;

        let (even_tuple, odd_tuple) = get_verification_tuples_with_rng(
            even_verifier,
            odd_verifier,
            &r1cs_proof.even_proof,
            &r1cs_proof.odd_proof,
            rng,
        )?;

        Ok((even_tuple, odd_tuple))
    }

    pub fn verify_host_and_return_tuples<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        rmc: Option<&mut RandomizedMultChecker<Affine<G0>>>,
    ) -> Result<(
        VerificationTuple<Affine<G0>>,
        VerificationTuple<Affine<G1>>,
        F0,
    )> {
        let (even_verifier, odd_verifier, challenge_h, comm_old, comm_new) = self
            .challenge_contribution::<Parameters0, Parameters1>(
                asset_id,
                fee_amount,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key.clone(),
            )?;

        let (even_tuple, odd_tuple) = self
            .verify_host_and_return_tuples_with_given_challenge::<_, Parameters0, Parameters1>(
                &challenge_h,
                even_verifier,
                odd_verifier,
                asset_id,
                fee_amount,
                updated_account_commitment,
                nullifier,
                account_tree_params,
                account_comm_key,
                rng,
                rmc,
                Some((comm_old, comm_new)),
            )?;

        Ok((even_tuple, odd_tuple, challenge_h))
    }

    /// verify sigma protocols and R1CS, then handle tuples.
    /// Takes `(even_verifier, odd_verifier, challenge)` from `challenge_contribution`.
    pub fn verify_host_with_challenge<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        challenge: &F0,
        even_verifier: Verifier<MerlinTranscript, Affine<G0>>,
        odd_verifier: Verifier<MerlinTranscript, Affine<G1>>,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<(
            &mut RandomizedMultChecker<Affine<G0>>,
            &mut RandomizedMultChecker<Affine<G1>>,
        )>,
    ) -> Result<()> {
        let rmc_0 = match rmc.as_mut() {
            Some((rmc_0, _)) => Some(&mut **rmc_0),
            None => None,
        };
        let (even_tuple, odd_tuple) = self
            .verify_host_and_return_tuples_with_given_challenge::<_, Parameters0, Parameters1>(
                challenge,
                even_verifier,
                odd_verifier,
                asset_id,
                fee_amount,
                updated_account_commitment,
                nullifier,
                account_tree_params,
                account_comm_key,
                rng,
                rmc_0,
                None,
            )?;
        handle_verification_tuples(even_tuple, odd_tuple, account_tree_params, rmc)
    }

    /// complete host verification from scratch.
    /// Returns the derived challenge for use in auth-proof coordination.
    pub fn verify_host<
        R: CryptoRngCore,
        Parameters0: DiscreteLogParameters,
        Parameters1: DiscreteLogParameters,
    >(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        nullifier: Affine<G0>,
        root: &Root<L, 1, G0, G1>,
        nonce: &[u8],
        account_tree_params: &SelRerandProofParametersNew<G0, G1, Parameters0, Parameters1>,
        account_comm_key: impl AccountCommitmentKeyTrait<Affine<G0>>,
        rng: &mut R,
        mut rmc: Option<(
            &mut RandomizedMultChecker<Affine<G0>>,
            &mut RandomizedMultChecker<Affine<G1>>,
        )>,
    ) -> Result<F0> {
        let rmc_0 = match rmc.as_mut() {
            Some((rmc_0, _)) => Some(&mut **rmc_0),
            None => None,
        };
        let (even_tuple, odd_tuple, challenge_h) = self
            .verify_host_and_return_tuples::<_, Parameters0, Parameters1>(
                asset_id,
                fee_amount,
                updated_account_commitment,
                nullifier,
                root,
                nonce,
                account_tree_params,
                account_comm_key,
                rng,
                rmc_0,
            )?;
        handle_verification_tuples(even_tuple, odd_tuple, account_tree_params, rmc)?;
        Ok(challenge_h)
    }

    fn old_and_new_host_commitments(
        &self,
        asset_id: AssetId,
        fee_amount: Balance,
        updated_account_commitment: FeeAccountStateCommitment<Affine<G0>>,
        asset_id_gen: Affine<G0>,
        balance_gen: Affine<G0>,
    ) -> Result<(Affine<G0>, Affine<G0>)> {
        let asset_id_comm = (asset_id_gen * F0::from(asset_id)).into_affine();
        let y_old = self
            .partial
            .re_randomized_path
            .path
            .get_rerandomized_leaf()?
            .into_group()
            - asset_id_comm
            - (balance_gen * F0::from(fee_amount))
            - self
                .commitment_proof
                .auth_proof
                .partial_re_randomized_account_commitment;
        let y_old_affine = y_old.into_affine();

        let y_new = updated_account_commitment.0.into_group()
            - asset_id_comm
            - self
                .commitment_proof
                .auth_proof
                .partial_updated_account_commitment;
        let y_new_affine = y_new.into_affine();
        Ok((y_old_affine, y_new_affine))
    }
}

/// Generators for the re-randomized leaf Schnorr proof (solo, with sk).
/// Order: [sk_gen, balance_gen, current_rho_gen, rho_gen, current_randomness_gen, randomness_gen, B_blinding]
pub fn acc_old_gens_with_sk<G0: SWCurveConfig + Clone + Copy>(
    account_comm_key: &impl AccountCommitmentKeyTrait<Affine<G0>>,
    blinding_gen: Affine<G0>,
) -> [Affine<G0>; 7] {
    [
        account_comm_key.sk_gen(),
        account_comm_key.balance_gen(),
        account_comm_key.current_rho_gen(),
        account_comm_key.rho_gen(),
        account_comm_key.current_randomness_gen(),
        account_comm_key.randomness_gen(),
        blinding_gen,
    ]
}

/// Generators for the new account commitment Schnorr proof (solo, with sk).
/// Order: [sk_gen, balance_gen, current_rho_gen, rho_gen, current_randomness_gen, randomness_gen]
pub fn acc_new_gens_with_sk<G0: SWCurveConfig + Clone + Copy>(
    account_comm_key: &impl AccountCommitmentKeyTrait<Affine<G0>>,
) -> [Affine<G0>; 6] {
    [
        account_comm_key.sk_gen(),
        account_comm_key.balance_gen(),
        account_comm_key.current_rho_gen(),
        account_comm_key.rho_gen(),
        account_comm_key.current_randomness_gen(),
        account_comm_key.randomness_gen(),
    ]
}

/// Generators for the re-randomized leaf Schnorr proof (split, without sk).
/// AuthProofFeePayment handles `sk_gen*sk + B_blinding*auth_rerandomization`, the host proves the rest
/// including its share of the B_blinding rerandomization.
/// Order: [balance_gen, current_rho_gen, rho_gen, current_randomness_gen, randomness_gen, B_blinding]
pub fn acc_old_gens_without_sk<G0: SWCurveConfig + Clone + Copy>(
    account_comm_key: &impl AccountCommitmentKeyTrait<Affine<G0>>,
    blinding_gen: Affine<G0>,
) -> [Affine<G0>; 6] {
    [
        account_comm_key.balance_gen(),
        account_comm_key.current_rho_gen(),
        account_comm_key.rho_gen(),
        account_comm_key.current_randomness_gen(),
        account_comm_key.randomness_gen(),
        blinding_gen,
    ]
}

/// Generators for the new account commitment Schnorr proof (without sk).
/// Order: [balance_gen, current_rho_gen, rho_gen, current_randomness_gen, randomness_gen]
pub fn acc_new_gens_without_sk<G0: SWCurveConfig + Clone + Copy>(
    account_comm_key: &impl AccountCommitmentKeyTrait<Affine<G0>>,
) -> [Affine<G0>; 5] {
    [
        account_comm_key.balance_gen(),
        account_comm_key.current_rho_gen(),
        account_comm_key.rho_gen(),
        account_comm_key.current_randomness_gen(),
        account_comm_key.randomness_gen(),
    ]
}

/// Generators for the host's new account commitment Schnorr proof in the split fee payment.
/// `AuthProofFeePayment` proves `sk_gen*sk + B_blinding*auth_new_randomness`, the host proves the
/// rest, including the full new randomness and its `B_blinding` share.
/// Order: [balance_gen, current_rho_gen, rho_gen, current_randomness_gen, randomness_gen, B_blinding]
pub fn acc_new_gens_split<G0: SWCurveConfig + Clone + Copy>(
    account_comm_key: &impl AccountCommitmentKeyTrait<Affine<G0>>,
    blinding_gen: Affine<G0>,
) -> [Affine<G0>; 6] {
    [
        account_comm_key.balance_gen(),
        account_comm_key.current_rho_gen(),
        account_comm_key.rho_gen(),
        account_comm_key.current_randomness_gen(),
        account_comm_key.randomness_gen(),
        blinding_gen,
    ]
}

/// Blindings created by [`init_acc_comm`]. The ones for `initial_rho`, `old_rho`, `new_rho`,
/// `initial_randomness`, old randomness and new randomness are shared with the BP
/// randomness-relations T-values so their responses can be reused at verification.
#[derive(Clone, Debug, Zeroize, ZeroizeOnDrop)]
pub struct AccCommBlindings<F: PrimeField> {
    pub new_balance_blinding: F,
    pub old_rho_blinding: F,
    pub new_rho_blinding: F,
    pub initial_rho_blinding: F,
    /// Blinding of the (current) randomness witness in the old commitment
    pub old_randomness_blinding: F,
    /// Blinding of the (current) randomness witness in the new commitment
    pub new_randomness_blinding: F,
    pub initial_randomness_blinding: F,
}

/// create SchnorrCommitments for fee account commitment Schnorr proofs.
/// When `sk_blinding` is `Some`, sk generators are included at position 0.
/// When `new_randomness_blinding` is `Some`, it's used for the randomness blinding of the new commitment;
/// otherwise a random value is used.
/// When `new_blinding_gen` is `Some`, the new commitment gets a last term on it (the host's share of
/// the split new commitment's blinding), whose blinding is returned.
///
/// Returns `(t_acc_old, t_acc_new, blindings, new_rerandomization_blinding)`.
fn init_acc_comm<R: CryptoRngCore, G: SWCurveConfig + Clone + Copy>(
    rng: &mut R,
    account_comm_key: impl AccountCommitmentKeyTrait<Affine<G>>,
    blinding_gen: Affine<G>,
    sk_blinding: Option<G::ScalarField>,
    new_randomness_blinding: Option<G::ScalarField>,
    new_blinding_gen: Option<Affine<G>>,
) -> (
    SchnorrCommitment<Affine<G>>,
    SchnorrCommitment<Affine<G>>,
    AccCommBlindings<G::ScalarField>,
    Option<G::ScalarField>,
) {
    let new_balance_blinding = G::ScalarField::rand(rng);
    let old_rho_blinding = G::ScalarField::rand(rng);
    let new_rho_blinding = G::ScalarField::rand(rng);
    let initial_rho_blinding = G::ScalarField::rand(rng);
    let old_randomness_blinding = G::ScalarField::rand(rng);
    let new_randomness_blinding =
        new_randomness_blinding.unwrap_or_else(|| G::ScalarField::rand(rng));
    let initial_randomness_blinding = G::ScalarField::rand(rng);

    let mut old_gens = Vec::new();
    let mut old_blindings = Vec::new();
    let mut new_gens = Vec::new();
    let mut new_blindings = Vec::new();

    if let Some(sk_b) = sk_blinding {
        old_gens.push(account_comm_key.sk_gen());
        old_blindings.push(sk_b);
        new_gens.push(account_comm_key.sk_gen());
        new_blindings.push(sk_b);
    }

    old_gens.extend_from_slice(&[
        account_comm_key.balance_gen(),
        account_comm_key.current_rho_gen(),
        account_comm_key.rho_gen(),
        account_comm_key.current_randomness_gen(),
        account_comm_key.randomness_gen(),
        blinding_gen,
    ]);
    old_blindings.extend_from_slice(&[
        new_balance_blinding,
        old_rho_blinding,
        initial_rho_blinding,
        old_randomness_blinding,
        initial_randomness_blinding,
        G::ScalarField::rand(rng),
    ]);

    new_gens.extend_from_slice(&[
        account_comm_key.balance_gen(),
        account_comm_key.current_rho_gen(),
        account_comm_key.rho_gen(),
        account_comm_key.current_randomness_gen(),
        account_comm_key.randomness_gen(),
    ]);
    new_blindings.extend_from_slice(&[
        new_balance_blinding,
        new_rho_blinding,
        initial_rho_blinding,
        new_randomness_blinding,
        initial_randomness_blinding,
    ]);
    let new_rerandomization_blinding = new_blinding_gen.map(|g| {
        let b = G::ScalarField::rand(rng);
        new_gens.push(g);
        new_blindings.push(b);
        b
    });

    let t_acc_old = SchnorrCommitment::new(&old_gens, old_blindings);
    let t_acc_new = SchnorrCommitment::new(&new_gens, new_blindings);

    (
        t_acc_old,
        t_acc_new,
        AccCommBlindings {
            new_balance_blinding,
            old_rho_blinding,
            new_rho_blinding,
            initial_rho_blinding,
            old_randomness_blinding,
            new_randomness_blinding,
            initial_randomness_blinding,
        },
        new_rerandomization_blinding,
    )
}

/// generate responses for fee account commitment Schnorr proofs.
/// When `sk` is `Some`, it appears at position 0 of old witnesses;
/// new-commitment partial-response indices are shifted accordingly.
/// `new_rerandomization` is the witness of the last new-commitment term created by `init_acc_comm`
/// for `new_blinding_gen`.
///
/// Returns `(resp_acc_old, resp_acc_new)`.
fn resp_acc_comm<G: SWCurveConfig + Clone + Copy>(
    t_acc_old: &SchnorrCommitment<Affine<G>>,
    t_acc_new: &SchnorrCommitment<Affine<G>>,
    challenge: &G::ScalarField,
    sk: Option<G::ScalarField>,
    new_balance: G::ScalarField,
    old_rho: G::ScalarField,
    initial_rho: G::ScalarField,
    old_randomness: G::ScalarField,
    initial_randomness: G::ScalarField,
    rerandomization: G::ScalarField,
    new_rho: G::ScalarField,
    new_randomness: G::ScalarField,
    new_rerandomization: Option<G::ScalarField>,
) -> Result<(
    SchnorrResponse<Affine<G>>,
    PartialSchnorrResponse<Affine<G>>,
)> {
    let mut old_wits = Vec::new();
    let offset = if let Some(sk_val) = sk {
        old_wits.push(sk_val);
        1
    } else {
        0
    };
    old_wits.extend_from_slice(&[
        new_balance,
        old_rho,
        initial_rho,
        old_randomness,
        initial_randomness,
        rerandomization,
    ]);

    let resp_acc_old = t_acc_old.response(&old_wits, challenge)?;

    let mut new_wits = BTreeMap::new();
    new_wits.insert(1 + offset, new_rho);
    new_wits.insert(3 + offset, new_randomness);
    if let Some(r) = new_rerandomization {
        new_wits.insert(5 + offset, r);
    }
    let resp_acc_new = t_acc_new.partial_response(new_wits, challenge)?;

    Ok((resp_acc_old, resp_acc_new))
}

/// BP commitment and matching Schnorr T-value for the fee-account randomness relations.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct FeeRandomnessRelationsProtocol<G: AffineRepr> {
    /// BP vector commitment to
    /// `[initial_rho, rho_old, rho_new, initial_randomness, randomness_old, randomness_new]`
    #[zeroize(skip)]
    comm: G,
    comm_blinding: G::ScalarField,
    /// Schnorr commitment over `[B_blinding, g_0..g_5]` used to prove knowledge of the openings
    t_bp: SchnorrCommitment<G>,
}

/// Creates the BP commitment and matching Schnorr T-value enforcing the fee-account randomness
/// relations `rho_new = rho_old * initial_rho` and
/// `randomness_new = randomness_old * initial_randomness`.
fn init_bp_randomness_relations<R: CryptoRngCore, G0>(
    rng: &mut R,
    account: &FeeAccountState<Affine<G0>>,
    updated_account: &FeeAccountState<Affine<G0>>,
    blindings: &AccCommBlindings<G0::ScalarField>,
    prover: &mut Prover<MerlinTranscript, Affine<G0>>,
    pc_gens: &PedersenGens<Affine<G0>>,
    bp_gens: &BulletproofGens<Affine<G0>>,
) -> FeeRandomnessRelationsProtocol<Affine<G0>>
where
    G0: SWCurveConfig + Copy,
{
    let mut wits = vec![
        account.initial_rho,
        account.rho,
        updated_account.rho,
        account.initial_randomness,
        account.randomness,
        updated_account.randomness,
    ];
    let comm_blinding = G0::ScalarField::rand(rng);

    let (comm, mut vars) = prover.commit_vec(&wits, comm_blinding, bp_gens);
    enforce_constraints_for_randomness_relations(prover, &mut vars);

    let t_bp = SchnorrCommitment::new(
        &bp_gens_vec_for_randomness_relations(pc_gens, bp_gens),
        vec![
            G0::ScalarField::rand(rng),
            blindings.initial_rho_blinding,
            blindings.old_rho_blinding,
            blindings.new_rho_blinding,
            blindings.initial_randomness_blinding,
            blindings.old_randomness_blinding,
            blindings.new_randomness_blinding,
        ],
    );

    wits.zeroize();

    FeeRandomnessRelationsProtocol {
        comm,
        comm_blinding,
        t_bp,
    }
}

/// verify fee account commitment Schnorr proofs (old + new).
/// When `has_sk` is true, uses with-sk generators and shares sk + balance;
/// otherwise uses without-sk generators and shares only balance.
/// When `new_blinding_gen` is `Some`, the new commitment has a last term on it.
fn verify_acc_comm<G: SWCurveConfig + Clone + Copy>(
    resp_acc_old: &SchnorrResponse<Affine<G>>,
    resp_acc_new: &PartialSchnorrResponse<Affine<G>>,
    y_old: Affine<G>,
    y_new: Affine<G>,
    account_comm_key: impl AccountCommitmentKeyTrait<Affine<G>>,
    blinding_gen: Affine<G>,
    new_blinding_gen: Option<Affine<G>>,
    has_sk: bool,
    challenge: &G::ScalarField,
    mut rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
) -> Result<()> {
    let expected_old = if has_sk { 7 } else { 6 };
    if resp_acc_old.len() != expected_old {
        return Err(Error::DifferentNumberOfResponsesForSigmaProtocol(
            expected_old,
            resp_acc_old.len(),
        ));
    }
    let expected_new = if new_blinding_gen.is_some() { 3 } else { 2 };
    if resp_acc_new.responses.len() != expected_new {
        return Err(Error::DifferentNumberOfResponsesForSigmaProtocol(
            expected_new,
            resp_acc_new.responses.len(),
        ));
    }

    let offset = if has_sk { 1usize } else { 0 };

    let mut missing_resps = BTreeMap::new();
    if has_sk {
        missing_resps.insert(0, resp_acc_old.0[0]); // sk
    }
    missing_resps.insert(offset, resp_acc_old.0[offset]); // balance
    // `initial_rho` and `initial_randomness` are unchanged between the old and new commitments.
    missing_resps.insert(offset + 2, resp_acc_old.0[offset + 2]);
    missing_resps.insert(offset + 4, resp_acc_old.0[offset + 4]);

    let (old_gens, mut new_gens): (Vec<Affine<G>>, Vec<Affine<G>>) = if has_sk {
        (
            acc_old_gens_with_sk(&account_comm_key, blinding_gen).to_vec(),
            acc_new_gens_with_sk(&account_comm_key).to_vec(),
        )
    } else {
        (
            acc_old_gens_without_sk(&account_comm_key, blinding_gen).to_vec(),
            acc_new_gens_without_sk(&account_comm_key).to_vec(),
        )
    };
    new_gens.extend(new_blinding_gen);

    verify_schnorr_resp_or_rmc!(rmc, resp_acc_old, old_gens, y_old, challenge);
    verify_partial_schnorr_resp_or_rmc!(
        rmc,
        resp_acc_new,
        new_gens,
        y_new,
        challenge,
        missing_resps,
    );

    Ok(())
}

pub fn ensure_same_accounts_without_sk<G: AffineRepr>(
    old_state: &FeeAccountState<G>,
    new_state: &FeeAccountState<G>,
    has_balance_changed: bool,
) -> Result<()> {
    #[cfg(feature = "ignore_prover_input_sanitation")]
    {
        return Ok(());
    }

    #[cfg(not(feature = "ignore_prover_input_sanitation"))]
    {
        if old_state.asset_id != new_state.asset_id {
            return Err(Error::ProofGenerationError(format!(
                "Asset ID mismatch between old and new fee account states: old = {}, new = {}",
                old_state.asset_id, new_state.asset_id
            )));
        }
        if old_state.initial_rho != new_state.initial_rho {
            return Err(Error::ProofGenerationError(
                "Initial rho mismatch between old and new fee account states".to_string(),
            ));
        }
        if old_state.initial_randomness != new_state.initial_randomness {
            return Err(Error::ProofGenerationError(
                "Initial randomness mismatch between old and new fee account states".to_string(),
            ));
        }
        if has_balance_changed {
            if old_state.balance == new_state.balance {
                return Err(Error::ProofGenerationError(
                    "Balance should have changed but it hasn't".to_string(),
                ));
            }
        } else {
            if old_state.balance != new_state.balance {
                return Err(Error::ProofGenerationError(
                    "Balance shouldn't have changed but it has".to_string(),
                ));
            }
        }
        if old_state.rho * old_state.initial_rho != new_state.rho {
            return Err(Error::ProofGenerationError(
                "Rho not correctly updated in new fee account state".to_string(),
            ));
        }
        if old_state.randomness * old_state.initial_randomness != new_state.randomness {
            return Err(Error::ProofGenerationError(
                "Randomness not correctly updated in new fee account state".to_string(),
            ));
        }
        Ok(())
    }
}

pub fn ensure_same_pk<G: AffineRepr>(
    old_state: &FeeAccountState<G>,
    new_state: &FeeAccountState<G>,
) -> Result<()> {
    #[cfg(feature = "ignore_prover_input_sanitation")]
    {
        return Ok(());
    }

    #[cfg(not(feature = "ignore_prover_input_sanitation"))]
    {
        if old_state.pk != new_state.pk {
            return Err(Error::ProofGenerationError(
                "Public key mismatch between old and new account states".to_string(),
            ));
        }
        Ok(())
    }
}

pub fn ensure_correct_account_state<G: AffineRepr>(
    old_state: &FeeAccountState<G>,
    new_state: &FeeAccountState<G>,
    amount: Balance,
    has_balance_decreased: bool,
) -> Result<()> {
    #[cfg(feature = "ignore_prover_input_sanitation")]
    {
        return Ok(());
    }

    #[cfg(not(feature = "ignore_prover_input_sanitation"))]
    {
        // Ensure accounts are consistent (same pk, asset_id)
        if old_state.pk != new_state.pk {
            return Err(Error::ProofGenerationError(
                "Public key mismatch between old and new account states".to_string(),
            ));
        }
        if old_state.asset_id != new_state.asset_id {
            return Err(Error::ProofGenerationError(format!(
                "Asset ID mismatch between old and new account states: old = {}, new = {}",
                old_state.asset_id, new_state.asset_id
            )));
        }
        if has_balance_decreased {
            let expected_balance = old_state.balance.checked_sub(amount).ok_or_else(|| {
                Error::ProofGenerationError("Balance decrease underflow".to_string())
            })?;
            if new_state.balance != expected_balance {
                return Err(Error::ProofGenerationError(
                    "Balance decrease incorrect".to_string(),
                ));
            }
        } else {
            let expected_balance = old_state.balance.checked_add(amount).ok_or_else(|| {
                Error::ProofGenerationError("Balance increase overflow".to_string())
            })?;
            if new_state.balance != expected_balance {
                return Err(Error::ProofGenerationError(
                    "Balance increase incorrect".to_string(),
                ));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
pub mod tests {
    #![allow(deprecated)]

    use super::*;
    use crate::account::tests::setup_gens_new;
    use crate::account_registration::tests::{setup_comm_key, test_params_for_poseidon2};
    use crate::keys::VerKey;
    use crate::keys::keygen_sig;
    use crate::poseidon_impls::poseidon_2::Poseidon_hash_2_simple;
    use crate::util::{add_verification_tuples_batches_to_rmc, batch_verify_bp, verify_rmc};
    use crate::util::{handle_verification_tuple, make_ledger_nonce};
    use ark_ec_divisors::curves::{pallas::PallasParams, vesta::VestaParams};
    use curve_tree_relations::curve_tree::CurveTree;
    use dock_crypto_utils::randomized_mult_checker::RandomizedMultChecker;
    use polymesh_dart_common::MAX_FEE_BALANCE;
    use std::time::Instant;

    type PallasParameters = ark_pallas::PallasConfig;
    type VestaParameters = ark_vesta::VestaConfig;
    type PallasA = ark_pallas::Affine;
    type F0 = ark_pallas::Fr;
    type F1 = ark_vesta::Fr;

    pub fn new_fee_account<R: CryptoRngCore, G: AffineRepr<ScalarField = F0>>(
        rng: &mut R,
        asset_id: AssetId,
        pk: VerKey<G>,
        balance: Balance,
    ) -> FeeAccountState<G> {
        new_fee_account_with_rho_randomness(rng, asset_id, pk, balance, 0).0
    }

    /// Returns `(FeeAccountState, rho_randomness)` for `counter`.
    pub fn new_fee_account_with_rho_randomness<
        R: CryptoRngCore,
        G: AffineRepr<ScalarField = F0>,
    >(
        rng: &mut R,
        asset_id: AssetId,
        pk: VerKey<G>,
        balance: Balance,
        counter: NullifierSkGenCounter,
    ) -> (FeeAccountState<G>, F0) {
        FeeAccountState::new(
            rng,
            pk.0,
            balance,
            asset_id,
            counter,
            test_params_for_poseidon2(),
        )
        .unwrap()
    }

    #[test]
    fn fee_account_init() {
        // No proofs: just build a fee account, check its asset_id/balance/pk fields are stored, and that it commits without error.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");

        let asset_id = 1;
        let balance = 1000;

        let (_sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());

        let fee_account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i.clone(), balance);
        assert_eq!(fee_account.asset_id, asset_id);
        assert_eq!(fee_account.balance, balance);
        assert_eq!(fee_account.pk, pk_i.0);

        fee_account.commit(&account_comm_key).unwrap();

        assert!(
            FeeAccountState::new(
                &mut rng,
                pk_i.0,
                MAX_FEE_BALANCE + 1,
                asset_id,
                0,
                test_params_for_poseidon2()
            )
            .is_err()
        );
    }

    #[test]
    fn fee_rho_context_binds_pk_asset_id_counter() {
        let mut rng = rand::thread_rng();
        let account_comm_key = setup_comm_key(b"testing");
        let params = test_params_for_poseidon2();
        let (_, pk_1) = keygen_sig::<_, PallasA>(&mut rng, account_comm_key.sk_gen());
        let (_, pk_2) = keygen_sig::<_, PallasA>(&mut rng, account_comm_key.sk_gen());

        let ctx = fee_rho_context(&pk_1.0, 1, 0).unwrap();
        assert_eq!(ctx, fee_rho_context(&pk_1.0, 1, 0).unwrap());
        assert_ne!(ctx, fee_rho_context(&pk_2.0, 1, 0).unwrap());
        assert_ne!(ctx, fee_rho_context(&pk_1.0, 2, 0).unwrap());
        assert_ne!(ctx, fee_rho_context(&pk_1.0, 1, 1).unwrap());
        assert!(fee_rho_context(&PallasA::zero(), 1, 0).is_err());

        // Same rho_randomness under a different key gives a different initial_rho
        let rho_randomness = F0::rand(&mut rng);
        let rho_1 = fee_initial_rho(&pk_1.0, 1, 0, rho_randomness, params).unwrap();
        let rho_2 = fee_initial_rho(&pk_2.0, 1, 0, rho_randomness, params).unwrap();
        assert_ne!(rho_1, rho_2);
        assert_eq!(
            rho_1,
            Poseidon_hash_2_simple(rho_randomness, ctx, params).unwrap()
        );

        let (state, rr) =
            new_fee_account_with_rho_randomness::<_, PallasA>(&mut rng, 1, pk_1.clone(), 10, 0);
        assert_eq!(
            state.initial_rho,
            fee_initial_rho(&pk_1.0, 1, 0, rr, params).unwrap()
        );
        assert_eq!(state.rho, state.initial_rho);
        assert_eq!(state.randomness, state.initial_randomness);
    }

    #[test]
    fn fee_account_registration() {
        // Single-party (non-split) registration: one prover builds the whole RegTxnProof and the verifier accepts it. The _parallel/_sequential siblings split this across host + Ledger.
        let mut rng = rand::thread_rng();

        let (account_tree_params, account_comm_key, _) = setup_gens_new::<512>(b"testing");
        let pc_gens = account_tree_params.even_parameters.pc_gens();
        let bp_gens = account_tree_params.even_parameters.bp_gens();
        let params = test_params_for_poseidon2();

        let asset_id = 1;
        let balance = 1000;
        let counter = 3;

        let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());

        let (fee_account, rho_randomness) = new_fee_account_with_rho_randomness::<_, PallasA>(
            &mut rng, asset_id, pk_i, balance, counter,
        );
        let fee_account_comm = fee_account.commit(&account_comm_key).unwrap();

        let nonce = b"test-nonce";

        let clock = Instant::now();
        let reg_proof = RegTxnProof::new(
            &mut rng,
            sk_i.0,
            &fee_account,
            fee_account_comm.clone(),
            rho_randomness,
            counter,
            nonce,
            account_comm_key.clone(),
            pc_gens,
            bp_gens,
            params,
        )
        .unwrap();
        let prover_time = clock.elapsed();

        let verify = |proof: &RegTxnProof<PallasA>,
                      pk: &PallasA,
                      asset_id: AssetId,
                      counter: NullifierSkGenCounter,
                      rmc: Option<&mut RandomizedMultChecker<PallasA>>| {
            proof.verify(
                &mut rand::thread_rng(),
                pk,
                balance,
                asset_id,
                counter,
                &fee_account_comm,
                nonce,
                account_comm_key.clone(),
                pc_gens,
                bp_gens,
                params,
                rmc,
            )
        };

        let clock = Instant::now();
        verify(&reg_proof, &pk_i.0, asset_id, counter, None).unwrap();
        let verifier_time = clock.elapsed();

        let mut rmc = RandomizedMultChecker::new(F0::rand(&mut rng));
        verify(&reg_proof, &pk_i.0, asset_id, counter, Some(&mut rmc)).unwrap();
        rmc.verify().unwrap();

        println!("Proof size = {} bytes", reg_proof.compressed_size());
        println!("Prover time = {:?}", prover_time);
        println!("Verifier time = {:?}", verifier_time);

        // A different counter changes the Poseidon2 context
        assert!(verify(&reg_proof, &pk_i.0, asset_id, counter + 1, None).is_err());
        // A different asset id changes the context and the reduced commitment
        assert!(verify(&reg_proof, &pk_i.0, asset_id + 1, counter, None).is_err());
        let (_, pk_other) = keygen_sig::<_, PallasA>(&mut rng, account_comm_key.sk_gen());
        assert!(verify(&reg_proof, &pk_other.0, asset_id, counter, None).is_err());

        // A response map of the wrong size is an error, not a panic
        let mut bad = reg_proof.clone();
        bad.partial.resp_comm_rho_bp.responses.remove(&1);
        assert!(verify(&bad, &pk_i.0, asset_id, counter, None).is_err());
        let mut bad = reg_proof.clone();
        bad.partial
            .resp_comm_rho_bp
            .responses
            .insert(2, F0::rand(&mut rng));
        assert!(verify(&bad, &pk_i.0, asset_id, counter, None).is_err());
        let mut bad = reg_proof.clone();
        bad.partial
            .resp_comm_rho_bp
            .responses
            .insert(1, F0::rand(&mut rng));
        assert!(verify(&bad, &pk_i.0, asset_id, counter, None).is_err());
        let mut bad = reg_proof.clone();
        bad.partial.comm_rho_bp = PallasA::rand(&mut rng);
        assert!(verify(&bad, &pk_i.0, asset_id, counter, None).is_err());
    }

    #[test]
    fn fee_account_registration_rejects_unbound_initial_rho() {
        // A registered `initial_rho` must be `Poseidon2(rho_randomness, fee_rho_context(pk, asset_id, counter))`. The related-rho attack registers `initial_rho' = initial_rho^m` of a victim account.
        let mut rng = rand::thread_rng();
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<512>(b"testing");
        let pc_gens = account_tree_params.even_parameters.pc_gens();
        let bp_gens = account_tree_params.even_parameters.bp_gens();
        let params = test_params_for_poseidon2();
        let asset_id = 1;
        let balance = 1000;
        let counter = 0;

        let (_, pk_v) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let (victim, _) =
            new_fee_account_with_rho_randomness::<_, PallasA>(&mut rng, asset_id, pk_v, 0, 0);

        let (sk_a, pk_a) = keygen_sig::<_, PallasA>(&mut rng, account_comm_key.sk_gen());
        let related_rho = victim.initial_rho * victim.initial_rho;
        let attacker_randomness = F0::rand(&mut rng);
        let attacker = FeeAccountState {
            pk: pk_a.0,
            balance,
            asset_id,
            initial_rho: related_rho,
            initial_randomness: attacker_randomness,
            rho: related_rho,
            randomness: attacker_randomness,
        };
        let attacker_comm = attacker.commit(&account_comm_key).unwrap();

        let rho_randomness = F0::rand(&mut rng);
        let res = RegTxnProof::new(
            &mut rng,
            sk_a.0,
            &attacker,
            attacker_comm.clone(),
            rho_randomness,
            counter,
            b"nonce",
            account_comm_key.clone(),
            pc_gens,
            bp_gens,
            params,
        );

        #[cfg(not(feature = "ignore_prover_input_sanitation"))]
        assert!(res.is_err());

        #[cfg(feature = "ignore_prover_input_sanitation")]
        {
            let proof = res.unwrap();
            assert!(
                proof
                    .verify(
                        &mut rng,
                        &pk_a.0,
                        balance,
                        asset_id,
                        counter,
                        &attacker_comm,
                        b"nonce",
                        account_comm_key.clone(),
                        pc_gens,
                        bp_gens,
                        params,
                        None,
                    )
                    .is_err()
            );
        }
    }

    #[test]
    fn fee_account_registration_parallel() {
        // W2 (Parallel): Host and Ledger each build their own independent transcript.
        // Host derives challenge_h from public inputs + partial T-values.
        // Ledger derives challenge_l from its own auth-only transcript.
        // Verifier replicates each side's transcript independently.

        let mut rng = rand::thread_rng();
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<512>(b"testing");
        let pc_gens = account_tree_params.even_parameters.pc_gens();
        let bp_gens = account_tree_params.even_parameters.bp_gens();
        let params = test_params_for_poseidon2();
        let asset_id = 1;
        let balance = 1000;
        let counter = 0;
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let (fee_account, rho_randomness) =
            new_fee_account_with_rho_randomness::<_, PallasA>(&mut rng, asset_id, pk, balance, 0);
        let fee_account_comm = fee_account.commit(&account_comm_key).unwrap();
        let nonce = b"test-nonce";

        //  Host side: own transcript, public inputs + partial T-values
        let partial = RegTxnProofWithoutSkProtocol::new(
            &mut rng,
            &fee_account,
            fee_account_comm.clone(),
            rho_randomness,
            counter,
            nonce,
            account_comm_key.clone(),
            pc_gens,
            bp_gens,
            params,
        )
        .unwrap();

        //  Ledger side: own transcript, auth T-values only
        // Uses AuthProofOnlySk::new which internally builds an AUTH_TXN_LABEL transcript
        let sk_gen = account_comm_key.sk_gen();
        let auth_proof = AuthProofOnlySk::new_with_account_commitment(
            &mut rng,
            sk.0,
            pk.0,
            &fee_account_comm.0,
            nonce,
            &DeviceTxnType::FeeAccountRegistration { asset_id, balance },
            &sk_gen,
        )
        .unwrap();

        let reg_proof = RegTxnProof {
            partial,
            auth_proof,
        };

        //  Verify each side with its own independent challenge
        // recreate host transcript, derive challenge_h, verify partial
        let mut verifier = Verifier::new(MerlinTranscript::new(FEE_REG_TXN_LABEL));
        let reduced_acc_comm = reg_proof
            .partial
            .challenge_contribution_with_verifier(
                &pk.0,
                balance,
                asset_id,
                counter,
                &fee_account_comm,
                nonce,
                &account_comm_key,
                params,
                &mut verifier,
            )
            .unwrap();
        let challenge_h_v = verifier
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);
        reg_proof
            .partial
            .verify_with_challenge(
                reduced_acc_comm,
                &account_comm_key,
                pc_gens,
                bp_gens,
                &challenge_h_v,
                None,
            )
            .unwrap();
        let tuple = verifier
            .verification_scalars_and_points_with_rng(&reg_proof.partial.proof, &mut rng)
            .unwrap();
        handle_verification_tuple(tuple, pc_gens, bp_gens, None).unwrap();

        // Verify auth: uses its own AUTH_TXN_LABEL transcript
        let verify_auth = |commitment: &PallasA, txn_type: &DeviceTxnType| {
            reg_proof
                .auth_proof
                .verify_with_account_commitment(pk.0, commitment, nonce, txn_type, &sk_gen, None)
        };
        verify_auth(
            &fee_account_comm.0,
            &DeviceTxnType::FeeAccountRegistration { asset_id, balance },
        )
        .unwrap();

        assert!(
            verify_auth(
                &fee_account_comm.0,
                &DeviceTxnType::FeeAccountTopup {
                    asset_id,
                    amount: 10,
                }
            )
            .is_err()
        );

        assert!(
            verify_auth(
                &fee_account_comm.0,
                &DeviceTxnType::FeeAccountRegistration {
                    asset_id: 2,
                    balance
                }
            )
            .is_err()
        );

        assert!(
            verify_auth(
                &fee_account_comm.0,
                &DeviceTxnType::FeeAccountRegistration {
                    asset_id,
                    balance: balance + 1,
                }
            )
            .is_err()
        );

        assert!(
            verify_auth(
                &pk.0,
                &DeviceTxnType::FeeAccountRegistration { asset_id, balance }
            )
            .is_err()
        );

        // Without the account commitment, fee registration is rejected
        assert!(
            reg_proof
                .auth_proof
                .verify(
                    pk.0,
                    nonce,
                    &DeviceTxnType::FeeAccountRegistration { asset_id, balance },
                    &sk_gen,
                    None,
                )
                .is_err()
        );
    }

    #[test]
    fn fee_account_registration_sequential() {
        // W3 (Sequential): Host derives partial challenge first, sends it to Ledger.
        // Ledger uses the partial challenge (as part of the nonce) to create its auth proof.
        // Host uses the partial challenge to generate its partial proof.
        // Verifier replicates: derive partial challenge, verify partial; then verify auth with same nonce.

        let mut rng = rand::thread_rng();
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<512>(b"testing");
        let pc_gens = account_tree_params.even_parameters.pc_gens();
        let bp_gens = account_tree_params.even_parameters.bp_gens();
        let params = test_params_for_poseidon2();
        let asset_id = 1;
        let balance = 1000;
        let counter = 0;
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let (fee_account, rho_randomness) =
            new_fee_account_with_rho_randomness::<_, PallasA>(&mut rng, asset_id, pk, balance, 0);
        let fee_account_comm = fee_account.commit(&account_comm_key).unwrap();
        let nonce = b"test-nonce";

        //  Host builds its partial partial protocol, derives partial challenge
        let (partial_proto, mut prover) = RegTxnProofWithoutSkProtocol::init(
            &mut rng,
            &fee_account,
            fee_account_comm.clone(),
            rho_randomness,
            counter,
            nonce,
            account_comm_key.clone(),
            pc_gens,
            bp_gens,
            params,
        )
        .unwrap();
        let challenge_h = prover
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        // Host sends challenge_h to Ledger
        // Ledger creates auth proof with nonce = challenge_h_bytes + original_nonce
        let ledger_nonce = make_ledger_nonce(&challenge_h, nonce).unwrap();
        let sk_gen = account_comm_key.sk_gen();
        let auth_proof = AuthProofOnlySk::new_with_account_commitment(
            &mut rng,
            sk.0,
            pk.0,
            &fee_account_comm.0,
            &ledger_nonce,
            &DeviceTxnType::FeeAccountRegistration { asset_id, balance },
            &sk_gen,
        )
        .unwrap();

        // Host hashes auth_proof into the transcript to derive an updated challenge
        let challenge_h_final: F0 =
            append_auth_proof_and_get_challenge(&auth_proof, prover.transcript()).unwrap();

        let partial = partial_proto
            .gen_proof(&mut rng, &challenge_h_final, prover, bp_gens)
            .unwrap();

        let reg_proof = RegTxnProof {
            partial,
            auth_proof,
        };

        let verify = |counter: NullifierSkGenCounter| {
            reg_proof.verify_split(
                &mut rand::thread_rng(),
                &pk.0,
                balance,
                asset_id,
                counter,
                &fee_account_comm,
                nonce,
                account_comm_key.clone(),
                pc_gens,
                bp_gens,
                params,
                None,
            )
        };
        verify(counter).unwrap();
        assert!(verify(counter + 1).is_err());

        // The solo verifier does not accept a split proof
        assert!(
            reg_proof
                .verify(
                    &mut rng,
                    &pk.0,
                    balance,
                    asset_id,
                    counter,
                    &fee_account_comm,
                    nonce,
                    account_comm_key.clone(),
                    pc_gens,
                    bp_gens,
                    params,
                    None,
                )
                .is_err()
        );
    }

    #[test]
    fn fee_account_topup_txn() {
        // Single-party topup-in-curve-tree proof: prove + verify (regular and RMC), then check the verifier rejects a wrong increase_bal_by and a random (forged) nullifier.
        let mut rng = rand::thread_rng();

        // Setup begins
        const NUM_GENS: usize = 1 << 13; // minimum sufficient power of 2 (for height 4 curve tree)
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

        let asset_id = 1;

        // Issuer creates keys
        let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());

        let balance = 1000;
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, balance);
        let account_comm = account.commit(&account_comm_key).unwrap();

        // Add fee account commitment in curve tree
        // This tree size can be chosen independently of the one used for regular accounts and will likely be bigger
        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let increase_bal_by = 10;

        let nonce = b"test-nonce";

        let clock = Instant::now();

        let updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
        assert_eq!(updated_account.balance, account.balance + increase_bal_by);
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();

        let root = account_tree.root_node();

        let (proof, nullifier) = FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
            &mut rng,
            sk_i.0,
            increase_bal_by,
            &account,
            &updated_account,
            updated_account_comm,
            path,
            &root,
            nonce,
            &account_tree_params,
            account_comm_key.clone(),
        )
        .unwrap();

        let prover_time = clock.elapsed();

        let clock = Instant::now();
        proof
            .verify(
                pk_i.0,
                asset_id,
                increase_bal_by,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            )
            .unwrap();

        let verifier_time_regular = clock.elapsed();

        println!("L={L}, height={}", account_tree.height());

        let clock = Instant::now();
        let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
        let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
        proof
            .verify(
                pk_i.0,
                asset_id,
                increase_bal_by,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                Some((&mut rmc_0, &mut rmc_1)),
            )
            .unwrap();

        let start = Instant::now();
        verify_rmc(rmc_0, rmc_1).unwrap();
        println!("verify_rmc time: {:?}", start.elapsed());
        let verifier_time_rmc = clock.elapsed();

        println!("For topup txn");
        println!("total proof size = {}", proof.compressed_size());
        println!("total prover time = {:?}", prover_time);
        println!(
            "verifier time (regular) = {:?}, verifier time (RandomizedMultChecker) = {:?}",
            verifier_time_regular, verifier_time_rmc
        );

        assert_err!(
            proof.verify(
                pk_i.0,
                asset_id,
                increase_bal_by + 10,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            ),
            Error::SchnorrError(_)
        );

        assert_err!(
            proof.verify(
                pk_i.0,
                asset_id,
                increase_bal_by,
                updated_account_comm,
                PallasA::rand(&mut rng),
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            ),
            Error::SchnorrError(_)
        );
    }

    #[test]
    fn fee_account_topup_txn_parallel() {
        // W2 (Parallel): Host creates partial topup proof, Ledger creates auth proof independently.
        // Both use their own transcripts; challenges are independent.

        let mut rng = rand::thread_rng();
        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");
        let asset_id = 1;
        let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let balance = 1000;
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, balance);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let increase_bal_by = 10;
        let nonce = b"test-nonce";

        let updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
        let root = account_tree.root_node();

        //  Host side: creates transcripts/provers internally, derives challenge_h
        let pk_gen = account_comm_key.sk_gen();
        let (partial, nullifier) =
            FeeAccountTopupTxnWithoutSkProtocol::new::<_, PallasParams, VestaParams, _>(
                &mut rng,
                increase_bal_by,
                account.clone(),
                updated_account.clone(),
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

        //  Ledger side: own AUTH_TXN_LABEL transcript, independently
        let auth_proof = AuthProofOnlySk::new(
            &mut rng,
            sk_i.0,
            pk_i.0,
            nonce,
            &DeviceTxnType::FeeAccountTopup {
                asset_id,
                amount: increase_bal_by,
            },
            &pk_gen,
        )
        .unwrap();

        let proof = FeeAccountTopupTxnProof {
            auth_proof,
            partial,
        };

        //  verify each side with its own independent challenge
        let (even_verifier, odd_verifier) = proof
            .partial
            .verify_sigma_protocols::<PallasParams, VestaParams>(
                pk_i.0,
                asset_id,
                increase_bal_by,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

        let r1cs_proof = proof.partial.r1cs_proof.as_ref().unwrap();
        let (even_tuple, odd_tuple) = get_verification_tuples_with_rng(
            even_verifier,
            odd_verifier,
            &r1cs_proof.even_proof,
            &r1cs_proof.odd_proof,
            &mut rng,
        )
        .unwrap();
        handle_verification_tuples(even_tuple, odd_tuple, &account_tree_params, None).unwrap();

        // Verify auth proof using its own AUTH_TXN_LABEL transcript
        proof
            .auth_proof
            .verify(
                pk_i.0,
                nonce,
                &DeviceTxnType::FeeAccountTopup {
                    asset_id,
                    amount: increase_bal_by,
                },
                &pk_gen,
                None,
            )
            .unwrap();
    }

    #[test]
    fn fee_account_topup_txn_sequential() {
        // W3 (Sequential): Host derives partial challenge first, sends it to Ledger.
        // Ledger uses ledger_nonce = [challenge_h_bytes || original_nonce] for its own AUTH_TXN_LABEL transcript.
        // Host uses challenge_h to generate its partial proof.
        // Verifier replicates: derive partial challenge, verify partial, recompute ledger nonce, verify auth.

        let mut rng = rand::thread_rng();
        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");
        let asset_id = 1;
        let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let balance = 1000;
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, balance);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let increase_bal_by = 10;
        let nonce = b"test-nonce";

        let updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
        let root = account_tree.root_node();

        //  Host pre-challenge phase
        let pk_gen = account_comm_key.sk_gen();
        let (protocol, mut even_prover, odd_prover, nullifier) =
            FeeAccountTopupTxnWithoutSkProtocol::init::<_, PallasParams, VestaParams, _>(
                &mut rng,
                increase_bal_by,
                account.clone(),
                updated_account.clone(),
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

        let challenge_h = even_prover
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        //  Host sends challenge_h bytes to Ledger
        let mut challenge_h_bytes = Vec::new();
        challenge_h
            .serialize_compressed(&mut challenge_h_bytes)
            .unwrap();
        let ledger_nonce: Vec<u8> = challenge_h_bytes
            .iter()
            .chain(nonce.iter())
            .copied()
            .collect();
        let auth_proof = AuthProofOnlySk::new(
            &mut rng,
            sk_i.0,
            pk_i.0,
            &ledger_nonce,
            &DeviceTxnType::FeeAccountTopup {
                asset_id,
                amount: increase_bal_by,
            },
            &pk_gen,
        )
        .unwrap();

        // Host hashes auth_proof into the transcript to derive an updated challenge
        let mut auth_proof_bytes = Vec::new();
        auth_proof
            .serialize_compressed(&mut auth_proof_bytes)
            .unwrap();
        even_prover
            .transcript()
            .append_message(b"auth-proof", &auth_proof_bytes);
        let challenge_h_final = even_prover
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        //  Host post-challenge phase
        let mut partial = protocol.gen_proof(&challenge_h_final).unwrap();
        let (even_proof, odd_proof) = prove_with_rng(
            even_prover,
            odd_prover,
            &account_tree_params.even_parameters.bp_gens(),
            &account_tree_params.odd_parameters.bp_gens(),
            &mut rng,
        )
        .unwrap();
        partial.r1cs_proof = Some(BPProof {
            even_proof,
            odd_proof,
        });

        let proof = FeeAccountTopupTxnProof {
            auth_proof,
            partial,
        };

        //  derive partial challenge, verify partial, recompute ledger nonce, verify auth
        let (mut even_verifier, odd_verifier) = proof
            .partial
            .challenge_contribution::<PallasParams, VestaParams>(
                pk_i.0,
                asset_id,
                increase_bal_by,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

        let challenge_h_v = even_verifier
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        // Verifier recomputes ledger nonce from the partial challenge
        let mut challenge_h_v_bytes = Vec::new();
        challenge_h_v
            .serialize_compressed(&mut challenge_h_v_bytes)
            .unwrap();
        let ledger_nonce_v: Vec<u8> = challenge_h_v_bytes
            .iter()
            .chain(nonce.iter())
            .copied()
            .collect();
        proof
            .auth_proof
            .verify(
                pk_i.0,
                &ledger_nonce_v,
                &DeviceTxnType::FeeAccountTopup {
                    asset_id,
                    amount: increase_bal_by,
                },
                &pk_gen,
                None,
            )
            .unwrap();

        // Verifier hashes auth_proof into the transcript to derive the updated challenge
        let mut auth_proof_bytes_v = Vec::new();
        proof
            .auth_proof
            .serialize_compressed(&mut auth_proof_bytes_v)
            .unwrap();
        even_verifier
            .transcript()
            .append_message(b"auth-proof", &auth_proof_bytes_v);
        let challenge_h_final_v = even_verifier
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        proof
            .partial
            .verify_with_challenge::<PallasParams, VestaParams>(
                pk_i.0,
                asset_id,
                increase_bal_by,
                updated_account_comm,
                nullifier,
                &account_tree_params,
                account_comm_key.clone(),
                &challenge_h_final_v,
                None,
                None,
            )
            .unwrap();

        let r1cs_proof = proof.partial.r1cs_proof.as_ref().unwrap();
        let (even_tuple, odd_tuple) = get_verification_tuples_with_rng(
            even_verifier,
            odd_verifier,
            &r1cs_proof.even_proof,
            &r1cs_proof.odd_proof,
            &mut rng,
        )
        .unwrap();
        handle_verification_tuples(even_tuple, odd_tuple, &account_tree_params, None).unwrap();
    }

    #[test]
    fn fee_topup_rejects_zero_amount() {
        let mut rng = rand::thread_rng();

        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

        let asset_id = 1;

        let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());

        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, 1000);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let nonce = b"test-nonce";

        let updated_account = account.get_state_for_topup(0).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
        let root = account_tree.root_node();

        assert_err!(
            FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
                &mut rng,
                sk_i.0,
                0,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            ),
            Error::ZeroAmount
        );
    }

    #[test]
    fn fee_payment_rejects_zero_amount() {
        let mut rng = rand::thread_rng();

        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

        let asset_id = 1;

        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, 1000);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let nonce = b"a_txn_id,a_payee_id";

        let updated_account = account.get_state_for_payment(0).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
        let root = account_tree.root_node();

        assert_err!(
            FeePaymentProof::new::<_, PallasParams, VestaParams>(
                &mut rng,
                0,
                sk.0,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            ),
            Error::ZeroAmount
        );
    }

    #[test]
    fn fee_payment_proof() {
        let mut rng = rand::thread_rng();

        // Setup begins
        const NUM_GENS: usize = 1 << 13; // minimum sufficient power of 2 (for height 4 curve tree)
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

        let asset_id = 1;

        // Investor has fee payment account with some balance
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let balance = 1000;
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
        let account_comm = account.commit(&account_comm_key).unwrap();

        // This tree size can be chosen independently of the one used for regular accounts and will likely be bigger
        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let fee_amount = 10;

        // Or could be hash(a_txn_id, a_payee_id)
        let nonce = b"a_txn_id,a_payee_id";

        let clock = Instant::now();

        let updated_account = account.get_state_for_payment(fee_amount).unwrap();
        assert_eq!(updated_account.balance, account.balance - fee_amount);
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();

        let root = account_tree.root_node();

        let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
            &mut rng,
            fee_amount,
            sk.0,
            &account,
            &updated_account,
            updated_account_comm,
            path,
            &root,
            nonce,
            &account_tree_params,
            account_comm_key.clone(),
        )
        .unwrap();

        let prover_time = clock.elapsed();

        let clock = Instant::now();
        proof
            .verify(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            )
            .unwrap();

        let verifier_time_regular = clock.elapsed();

        println!("L={L}, height={}", account_tree.height());
        let clock = Instant::now();
        let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
        let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
        proof
            .verify(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                Some((&mut rmc_0, &mut rmc_1)),
            )
            .unwrap();
        verify_rmc(rmc_0, rmc_1).unwrap();
        let verifier_time_rmc = clock.elapsed();

        println!("For fee payment txn");
        println!("total proof size = {}", proof.compressed_size());
        println!("total prover time = {:?}", prover_time);
        println!(
            "verifier time (regular) = {:?}, verifier time (RandomizedMultChecker) = {:?}",
            verifier_time_regular, verifier_time_rmc
        );

        assert_err!(
            proof.verify(
                asset_id,
                fee_amount + 10,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            ),
            Error::ProofVerificationError(_),
            "Nullifier verification failed"
        );

        assert_err!(
            proof.verify(
                asset_id,
                fee_amount,
                updated_account_comm,
                PallasA::rand(&mut rng),
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            ),
            Error::ProofVerificationError(_),
            "Nullifier verification failed"
        );

        assert_err!(
            proof.verify(
                asset_id + 1,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            ),
            Error::ProofVerificationError(_),
            "Nullifier verification failed"
        );
    }

    #[test]
    fn fee_spend_with_identity_nullifier_rejected() {
        // A fee account with `rho = 0` has the identity as nullifier; topup and payment verification reject it.
        let mut rng = rand::thread_rng();

        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

        let asset_id = 1;
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let mut account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, 1000);
        account.rho = F0::from(0u64);
        account.initial_rho = F0::from(0u64);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &[account_comm.0],
            &account_tree_params,
            Some(6),
        )
        .unwrap();
        let root = account_tree.root_node();
        let nonce = b"test-nonce";

        let updated_account = account.get_state_for_topup(10).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
        let (proof, nullifier) = FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
            &mut rng,
            sk.0,
            10,
            &account,
            &updated_account,
            updated_account_comm,
            account_tree.get_path_to_leaf_for_proof(0, 0).unwrap(),
            &root,
            nonce,
            &account_tree_params,
            account_comm_key.clone(),
        )
        .unwrap();
        assert!(nullifier.is_zero());
        assert_err!(
            proof.verify(
                pk.0,
                asset_id,
                10,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            ),
            Error::PointAtIdentity
        );

        let updated_account = account.get_state_for_payment(10).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
        let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
            &mut rng,
            10,
            sk.0,
            &account,
            &updated_account,
            updated_account_comm,
            account_tree.get_path_to_leaf_for_proof(0, 0).unwrap(),
            &root,
            nonce,
            &account_tree_params,
            account_comm_key.clone(),
        )
        .unwrap();
        assert!(nullifier.is_zero());
        assert_err!(
            proof.verify(
                asset_id,
                10,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            ),
            Error::PointAtIdentity
        );
    }

    #[test]
    fn batch_fee_payment_proofs() {
        let mut rng = rand::thread_rng();

        // Setup begins
        const NUM_GENS: usize = 1 << 13; // minimum sufficient power of 2 (for height 4 curve tree)
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

        let asset_id = 1;

        let batch_size = 5;

        let mut accounts = Vec::with_capacity(batch_size);
        let mut sks = Vec::with_capacity(batch_size);
        let mut account_comms = Vec::with_capacity(batch_size);
        let mut updated_accounts = Vec::with_capacity(batch_size);
        let mut updated_account_comms = Vec::with_capacity(batch_size);
        let mut paths = Vec::with_capacity(batch_size);
        for _ in 0..batch_size {
            let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
            let balance = 1000;
            let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
            let account_comm = account.commit(&account_comm_key).unwrap();
            sks.push(sk);
            accounts.push(account);
            account_comms.push(account_comm);
        }

        let fee_amount = 10;

        let set = account_comms.iter().map(|x| x.0).collect::<Vec<_>>();
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(4),
        )
        .unwrap();

        for i in 0..batch_size {
            let updated_account = accounts[i].get_state_for_payment(fee_amount).unwrap();
            assert_eq!(updated_account.balance, accounts[i].balance - fee_amount);
            let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
            let path = account_tree.get_path_to_leaf_for_proof(i, 0).unwrap();
            updated_accounts.push(updated_account);
            updated_account_comms.push(updated_account_comm);
            paths.push(path);
        }

        let root = account_tree.root_node();

        // Create unique nonces for each proof
        let nonces: Vec<Vec<u8>> = (0..batch_size)
            .map(|i| format!("test_nonce_{}", i).into_bytes())
            .collect();

        let mut proofs = Vec::with_capacity(batch_size);
        let mut nullifiers = Vec::with_capacity(batch_size);

        for i in 0..batch_size {
            let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
                &mut rng,
                fee_amount,
                sks[i].0,
                &accounts[i],
                &updated_accounts[i],
                updated_account_comms[i],
                paths[i].clone(),
                &root,
                &nonces[i],
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();
            proofs.push(proof);
            nullifiers.push(nullifier);
        }

        let clock = Instant::now();

        for i in 0..batch_size {
            proofs[i]
                .verify(
                    asset_id,
                    fee_amount,
                    updated_account_comms[i],
                    nullifiers[i],
                    &root,
                    &nonces[i],
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                )
                .unwrap();
        }

        let verifier_time = clock.elapsed();

        let clock = Instant::now();

        let mut even_tuples = Vec::with_capacity(batch_size);
        let mut odd_tuples = Vec::with_capacity(batch_size);

        // These can also be done in parallel
        for i in 0..batch_size {
            let (even, odd) = proofs[i]
                .verify_and_return_tuples(
                    asset_id,
                    fee_amount,
                    updated_account_comms[i],
                    nullifiers[i],
                    &root,
                    &nonces[i],
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                )
                .unwrap();
            even_tuples.push(even);
            odd_tuples.push(odd);
        }

        let pre_msm_check = clock.elapsed();

        let clock = Instant::now();
        batch_verify_bp(
            even_tuples,
            odd_tuples,
            account_tree_params.even_parameters.pc_gens(),
            account_tree_params.odd_parameters.pc_gens(),
            account_tree_params.even_parameters.bp_gens(),
            account_tree_params.odd_parameters.bp_gens(),
        )
        .unwrap();

        let batch_verifier_time = pre_msm_check + clock.elapsed();

        let clock = Instant::now();

        let mut even_tuples = Vec::with_capacity(batch_size);
        let mut odd_tuples = Vec::with_capacity(batch_size);

        let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
        let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));

        for i in 0..batch_size {
            let (even, odd) = proofs[i]
                .verify_and_return_tuples(
                    asset_id,
                    fee_amount,
                    updated_account_comms[i],
                    nullifiers[i],
                    &root,
                    &nonces[i],
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    Some(&mut rmc_0),
                )
                .unwrap();
            even_tuples.push(even);
            odd_tuples.push(odd);
        }

        let pre_msm_check_rmc = clock.elapsed();

        let clock = Instant::now();
        add_verification_tuples_batches_to_rmc(
            even_tuples,
            odd_tuples,
            account_tree_params.even_parameters.pc_gens(),
            account_tree_params.odd_parameters.pc_gens(),
            account_tree_params.even_parameters.bp_gens(),
            account_tree_params.odd_parameters.bp_gens(),
            &mut rmc_0,
            &mut rmc_1,
        )
        .unwrap();
        verify_rmc(rmc_0, rmc_1).unwrap();
        let batch_verifier_rmc_time = pre_msm_check + clock.elapsed();

        println!(
            "For {batch_size} fee payment proofs, verifier time = {:?}, pre_msm_check time {:?}, total batch verifier time {:?}, \
            pre_msm_check_rmc time {:?}, total batch verifier_rmc time {:?}",
            verifier_time,
            pre_msm_check,
            batch_verifier_time,
            pre_msm_check_rmc,
            batch_verifier_rmc_time
        );
    }

    #[test]
    fn fee_payment_proof_parallel() {
        // W2 (Parallel): Host creates partial + host account commitment proof.
        // Ledger creates `AuthProofFeePayment` on its own `AUTH_TXN_LABEL` transcript.
        // Verifier checks host portion and auth portion independently.

        let mut rng = rand::thread_rng();
        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");
        let asset_id = 1;
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let balance = 1000;
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let fee_amount = 10;
        let nonce = b"test-nonce";

        let updated_account = account.get_state_for_payment(fee_amount).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
        let root = account_tree.root_node();

        //  Host side: creates partial + host account commitment (without sk)
        let (partial, host_commitment_proof, auth_rerandomization, auth_new_randomness, nullifier) =
            FeePaymentSplitProtocol::new::<_, PallasParams, VestaParams>(
                &mut rng,
                fee_amount,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

        //  Ledger side: creates AuthProofFeePayment on its own AUTH_TXN_LABEL transcript
        // Ledger needs: sk, auth's share of rerandomization/new_randomness, and public data from Host
        let rerandomized_leaf = partial.rerandomized_leaf().unwrap();

        let sk_gen = account_comm_key.sk_gen();
        let anchor_gen = account_tree_params.even_parameters.sl_params.pc_gens().B;
        let b_blinding = account_tree_params
            .even_parameters
            .sl_params
            .pc_gens()
            .B_blinding;

        let auth_proof = AuthProofFeePayment::new(
            &mut rng,
            sk.0,
            auth_rerandomization,
            auth_new_randomness,
            &rerandomized_leaf,
            &updated_account_comm.0,
            nullifier,
            nonce,
            &DeviceTxnType::FeePayment {
                asset_id,
                amount: fee_amount,
            },
            sk_gen,
            b_blinding,
            anchor_gen,
        )
        .unwrap();

        let proof = FeePaymentSplitProof {
            partial,
            commitment_proof: AccountCommitmentsSplitProof {
                auth_proof,
                host_proof: host_commitment_proof,
            },
        };

        // Verify host
        let (even_tuple, odd_tuple, _) = proof
            .verify_host_and_return_tuples::<_, PallasParams, VestaParams>(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            )
            .unwrap();
        handle_verification_tuples(even_tuple, odd_tuple, &account_tree_params, None).unwrap();

        // Verify auth proof independently (its own AUTH_TXN_LABEL transcript)
        proof
            .commitment_proof
            .auth_proof
            .verify(
                &rerandomized_leaf,
                &updated_account_comm.0,
                nullifier,
                nonce,
                &DeviceTxnType::FeePayment {
                    asset_id,
                    amount: fee_amount,
                },
                sk_gen,
                b_blinding,
                anchor_gen,
                None,
            )
            .unwrap();
    }

    #[test]
    fn fee_payment_split_rejects_zero_amount() {
        let mut rng = rand::thread_rng();

        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");
        let asset_id = 1;
        let (_, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, 1000);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let nonce = b"test-nonce";

        let updated_account = account.get_state_for_payment(0).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
        let root = account_tree.root_node();

        assert_err!(
            FeePaymentSplitProtocol::new::<_, PallasParams, VestaParams>(
                &mut rng,
                0,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            ),
            Error::ZeroAmount
        );
    }

    /// Builds a split fee payment where the host gives the device `auth_new_randomness + delta`
    /// and publishes `C_new + B_blinding * delta`. Returns whether the host part verifies without and
    /// with `RandomizedMultChecker`, after asserting the auth proof does.
    fn split_payment_with_new_blinding_offset(delta: F0) -> (bool, bool) {
        let mut rng = rand::thread_rng();
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<{ 1 << 13 }>(b"testing");
        let asset_id = 1;
        let fee_amount = 10;
        let nonce = b"test-nonce";
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, 1000);
        let account_comm = account.commit(&account_comm_key).unwrap();
        let account_tree = CurveTree::<64, 1, PallasParameters, VestaParameters>::from_leaves(
            &[account_comm.0],
            &account_tree_params,
            Some(6),
        )
        .unwrap();
        let root = account_tree.root_node();
        let pc_gens = account_tree_params.even_parameters.sl_params.pc_gens();
        let (b_blinding, anchor_gen) = (pc_gens.B_blinding, pc_gens.B);

        let updated_account = account.get_state_for_payment(fee_amount).unwrap();
        let updated_account_comm = FeeAccountStateCommitment(
            (updated_account
                .commit(&account_comm_key)
                .unwrap()
                .0
                .into_group()
                + b_blinding * delta)
                .into_affine(),
        );
        let (partial, host_commitment_proof, auth_rerandomization, auth_new_randomness, nullifier) =
            FeePaymentSplitProtocol::new::<_, PallasParams, VestaParams>(
                &mut rng,
                fee_amount,
                &account,
                &updated_account,
                updated_account_comm,
                account_tree.get_path_to_leaf_for_proof(0, 0).unwrap(),
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();
        let rerandomized_leaf = partial.rerandomized_leaf().unwrap();
        let txn_type = DeviceTxnType::FeePayment {
            asset_id,
            amount: fee_amount,
        };
        let auth_proof = AuthProofFeePayment::new(
            &mut rng,
            sk.0,
            auth_rerandomization,
            auth_new_randomness + delta,
            &rerandomized_leaf,
            &updated_account_comm.0,
            nullifier,
            nonce,
            &txn_type,
            account_comm_key.sk_gen(),
            b_blinding,
            anchor_gen,
        )
        .unwrap();
        auth_proof
            .verify(
                &rerandomized_leaf,
                &updated_account_comm.0,
                nullifier,
                nonce,
                &txn_type,
                account_comm_key.sk_gen(),
                b_blinding,
                anchor_gen,
                None,
            )
            .unwrap();
        assert_ne!(auth_proof.partial_updated_account_commitment, pk.0);

        let proof = FeePaymentSplitProof {
            partial,
            commitment_proof: AccountCommitmentsSplitProof {
                auth_proof,
                host_proof: host_commitment_proof,
            },
        };
        let verified = proof
            .verify_host_and_return_tuples::<_, PallasParams, VestaParams>(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
            )
            .and_then(|(even_tuple, odd_tuple, _)| {
                handle_verification_tuples(even_tuple, odd_tuple, &account_tree_params, None)
            })
            .is_ok();

        let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
        let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
        let verified_with_rmc = proof
            .verify_host_and_return_tuples::<_, PallasParams, VestaParams>(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                Some(&mut rmc_0),
            )
            .and_then(|(even_tuple, odd_tuple, _)| {
                handle_verification_tuples(
                    even_tuple,
                    odd_tuple,
                    &account_tree_params,
                    Some((&mut rmc_0, &mut rmc_1)),
                )
            })
            .and_then(|_| verify_rmc(rmc_0, rmc_1))
            .is_ok();
        (verified, verified_with_rmc)
    }

    #[test]
    fn split_fee_payment_rejects_blinding_offset_in_new_commitment() {
        // The device's `B_blinding` share in the new commitment is anchored by `rand_new_comm_anchor`,
        // so a host that offsets it by `delta` (moving the new commitment off its opening) is rejected.
        assert_eq!(
            split_payment_with_new_blinding_offset(F0::from(0u8)),
            (true, true)
        );
        assert_eq!(
            split_payment_with_new_blinding_offset(F0::rand(&mut rand::thread_rng())),
            (false, false)
        );
    }

    #[test]
    fn fee_payment_rejects_misplaced_new_commitment_responses() {
        // `resp_acc_new` with the right number of responses under the wrong indices must return an
        // error, not panic.
        let mut rng = rand::thread_rng();
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<{ 1 << 13 }>(b"testing");
        let asset_id = 1;
        let fee_amount = 10;
        let nonce = b"test-nonce";
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, 1000);
        let account_comm = account.commit(&account_comm_key).unwrap();
        let account_tree = CurveTree::<64, 1, PallasParameters, VestaParameters>::from_leaves(
            &[account_comm.0],
            &account_tree_params,
            Some(6),
        )
        .unwrap();
        let root = account_tree.root_node();
        let updated_account = account.get_state_for_payment(fee_amount).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

        let (mut proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
            &mut rng,
            fee_amount,
            sk.0,
            &account,
            &updated_account,
            updated_account_comm,
            account_tree.get_path_to_leaf_for_proof(0, 0).unwrap(),
            &root,
            nonce,
            &account_tree_params,
            account_comm_key.clone(),
        )
        .unwrap();
        let responses = &mut proof.commitment_proof.resp_acc_new.responses;
        let r = responses.remove(&2u32).unwrap();
        responses.insert(0u32, r);
        assert!(
            proof
                .verify(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                )
                .is_err()
        );

        let (
            partial,
            mut host_commitment_proof,
            auth_rerandomization,
            auth_new_randomness,
            nullifier,
        ) = FeePaymentSplitProtocol::new::<_, PallasParams, VestaParams>(
            &mut rng,
            fee_amount,
            &account,
            &updated_account,
            updated_account_comm,
            account_tree.get_path_to_leaf_for_proof(0, 0).unwrap(),
            &root,
            nonce,
            &account_tree_params,
            account_comm_key.clone(),
        )
        .unwrap();
        let responses = &mut host_commitment_proof.resp_acc_new.responses;
        let r = responses.remove(&1u32).unwrap();
        responses.insert(0u32, r);
        let rerandomized_leaf = partial.rerandomized_leaf().unwrap();
        let pc_gens = account_tree_params.even_parameters.sl_params.pc_gens();
        let auth_proof = AuthProofFeePayment::new(
            &mut rng,
            sk.0,
            auth_rerandomization,
            auth_new_randomness,
            &rerandomized_leaf,
            &updated_account_comm.0,
            nullifier,
            nonce,
            &DeviceTxnType::FeePayment {
                asset_id,
                amount: fee_amount,
            },
            account_comm_key.sk_gen(),
            pc_gens.B_blinding,
            pc_gens.B,
        )
        .unwrap();
        let proof = FeePaymentSplitProof {
            partial,
            commitment_proof: AccountCommitmentsSplitProof {
                auth_proof,
                host_proof: host_commitment_proof,
            },
        };
        assert!(
            proof
                .verify_host_and_return_tuples::<_, PallasParams, VestaParams>(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                )
                .is_err()
        );
    }

    #[test]
    fn pallas_fr_smooth_order_divides_p_minus_1() {
        use core::str::FromStr;
        let smooth = F0::from(PALLAS_FR_SMOOTH_ORDER[0]);
        let cofactor =
            F0::from_str("17627503553531704781201602214972145569028026719617221564519").unwrap();
        assert_eq!(smooth * cofactor, -F0::from(1u8));
    }

    #[cfg(not(feature = "ignore_prover_input_sanitation"))]
    #[test]
    fn fee_registration_device_check() {
        use ark_ff::FftField;
        let mut rng = rand::thread_rng();
        let account_comm_key = setup_comm_key(b"testing");
        let params = test_params_for_poseidon2();
        let asset_id = 1;
        let balance = 1000;
        let counter = 2;
        let (_, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());

        let compute = |balance: Balance,
                       counter: NullifierSkGenCounter,
                       randomness: F0,
                       rho_randomness: F0| {
            fee_registration_account_commitment(
                &pk.0,
                asset_id,
                balance,
                counter,
                randomness,
                rho_randomness,
                params,
                &PALLAS_FR_SMOOTH_ORDER,
                &account_comm_key,
            )
        };

        // Equals the commitment of a new fee account.
        let (account, rho_randomness) = new_fee_account_with_rho_randomness::<_, PallasA>(
            &mut rng,
            asset_id,
            pk.clone(),
            balance,
            counter,
        );
        let comm = account.commit(&account_comm_key).unwrap();
        let randomness = account.initial_randomness;
        assert_eq!(
            compute(balance, counter, randomness, rho_randomness).unwrap(),
            comm
        );

        // `initial_randomness` of small order repeats the blinding sequence.
        for s in [
            F0::from(0u8),
            F0::from(1u8),
            -F0::from(1u8),
            F0::TWO_ADIC_ROOT_OF_UNITY,
        ] {
            assert!(compute(balance, counter, s, rho_randomness).is_err());
        }

        // Differs from the commitment of a state with another balance, counter, `rho_randomness` or a `rho` that isn't `initial_rho`.
        assert_ne!(
            compute(balance + 1, counter, randomness, rho_randomness).unwrap(),
            comm
        );
        assert_ne!(
            compute(balance, counter + 1, randomness, rho_randomness).unwrap(),
            comm
        );
        assert_ne!(
            compute(balance, counter, randomness, F0::rand(&mut rng)).unwrap(),
            comm
        );
        let mut rho_not_initial = account.clone();
        rho_not_initial.rho += F0::from(1u8);
        assert_ne!(comm, rho_not_initial.commit(&account_comm_key).unwrap());
    }

    #[cfg(all(
        feature = "nightly_mocking_tests",
        not(feature = "ignore_prover_input_sanitation")
    ))]
    #[test]
    fn fee_registration_device_check_rejects_small_order_initial_rho() {
        // `initial_rho` of small order repeats the nullifier sequence. `new_given_randomness` is mocked to return it.
        use ark_ff::FftField;
        use mocktopus::mocking::{MockResult, Mockable};
        let mut rng = rand::thread_rng();
        let account_comm_key = setup_comm_key(b"testing");
        let params = test_params_for_poseidon2();
        let (asset_id, balance, counter) = (1, 1000, 0);
        let (_, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let (account, rho_randomness) = new_fee_account_with_rho_randomness::<_, PallasA>(
            &mut rng,
            asset_id,
            pk.clone(),
            balance,
            counter,
        );

        for rho in [
            F0::from(0u8),
            F0::from(1u8),
            -F0::from(1u8),
            F0::TWO_ADIC_ROOT_OF_UNITY,
        ] {
            let mut state = account.clone();
            state.initial_rho = rho;
            state.rho = rho;
            FeeAccountState::<PallasA>::new_given_randomness
                .mock_safe(move |_, _, _, _, _, _, _| MockResult::Return(Ok(state.clone())));
            let res = fee_registration_account_commitment(
                &pk.0,
                asset_id,
                balance,
                counter,
                account.initial_randomness,
                rho_randomness,
                params,
                &PALLAS_FR_SMOOTH_ORDER,
                &account_comm_key,
            );
            FeeAccountState::<PallasA>::new_given_randomness.clear_mock();
            assert!(
                matches!(res, Err(Error::ProofGenerationError(ref m)) if m.contains("initial_rho"))
            );
        }
    }

    #[test]
    fn fee_payment_proof_sequential() {
        // W3 (Sequential): Host creates partial + host account commitment, derives challenge_h.
        // Host sends challenge_h to Ledger. Ledger uses ledger_nonce = challenge_h_bytes || original_nonce
        // for its own AUTH_TXN_LABEL transcript.
        // Verifier derives challenge_h, verifies host, reconstructs ledger_nonce, verifies auth.

        let mut rng = rand::thread_rng();
        const NUM_GENS: usize = 1 << 13;
        const L: usize = 64;
        let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");
        let asset_id = 1;
        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let balance = 1000;
        let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
        let account_comm = account.commit(&account_comm_key).unwrap();

        let set = vec![account_comm.0];
        let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
            &set,
            &account_tree_params,
            Some(6),
        )
        .unwrap();

        let fee_amount = 10;
        let nonce = b"test-nonce";

        let updated_account = account.get_state_for_payment(fee_amount).unwrap();
        let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
        let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
        let root = account_tree.root_node();

        //  Host creates partial + host account commitment
        let (protocol, mut even_prover, odd_prover, nullifier) =
            FeePaymentSplitProtocol::init::<_, PallasParams, VestaParams>(
                &mut rng,
                fee_amount,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

        let challenge_h = protocol.challenge_h;

        //  Host sends challenge_h to Ledger
        // Ledger creates auth proof with ledger_nonce = challenge_h_bytes || original_nonce
        let mut challenge_h_bytes = Vec::new();
        challenge_h
            .serialize_compressed(&mut challenge_h_bytes)
            .unwrap();
        let ledger_nonce: Vec<u8> = challenge_h_bytes
            .iter()
            .chain(nonce.iter())
            .copied()
            .collect();

        let rerandomized_leaf = protocol.rerandomized_leaf();

        let sk_gen = account_comm_key.sk_gen();
        let anchor_gen = account_tree_params.even_parameters.sl_params.pc_gens().B;
        let b_blinding = account_tree_params
            .even_parameters
            .sl_params
            .pc_gens()
            .B_blinding;

        let auth_proof = AuthProofFeePayment::new(
            &mut rng,
            sk.0,
            protocol.auth_rerandomization,
            protocol.auth_new_randomness,
            &rerandomized_leaf,
            &updated_account_comm.0,
            nullifier,
            &ledger_nonce,
            &DeviceTxnType::FeePayment {
                asset_id,
                amount: fee_amount,
            },
            sk_gen,
            b_blinding,
            anchor_gen,
        )
        .unwrap();

        // Host hashes auth_proof into the transcript to derive an updated challenge
        let mut auth_proof_bytes = Vec::new();
        auth_proof
            .serialize_compressed(&mut auth_proof_bytes)
            .unwrap();
        even_prover
            .transcript()
            .append_message(b"auth-proof", &auth_proof_bytes);
        let challenge_h_final = even_prover
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        // Gen proof by host
        let (partial, host_commitment_proof) = protocol
            .gen_proof(
                &challenge_h_final,
                even_prover,
                odd_prover,
                &account_tree_params,
                &mut rng,
            )
            .unwrap();

        let proof = FeePaymentSplitProof {
            partial,
            commitment_proof: AccountCommitmentsSplitProof {
                auth_proof,
                host_proof: host_commitment_proof,
            },
        };

        //  Verifier derives challenge_h from host's transcript
        let (mut even_verifier, odd_verifier, challenge_h_v, comm_old_v, comm_new_v) = proof
            .challenge_contribution::<PallasParams, VestaParams>(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

        //  Reconstruct ledger_nonce from verifier's challenge_h
        let mut challenge_h_v_bytes = Vec::new();
        challenge_h_v
            .serialize_compressed(&mut challenge_h_v_bytes)
            .unwrap();
        let ledger_nonce_v: Vec<u8> = challenge_h_v_bytes
            .iter()
            .chain(nonce.iter())
            .copied()
            .collect();

        //  Verify auth proof with reconstructed ledger_nonce
        proof
            .commitment_proof
            .auth_proof
            .verify(
                &rerandomized_leaf,
                &updated_account_comm.0,
                nullifier,
                &ledger_nonce_v,
                &DeviceTxnType::FeePayment {
                    asset_id,
                    amount: fee_amount,
                },
                sk_gen,
                b_blinding,
                anchor_gen,
                None,
            )
            .unwrap();

        // Verifier hashes auth_proof into the transcript to derive the updated challenge
        let mut auth_proof_bytes_v = Vec::new();
        proof
            .commitment_proof
            .auth_proof
            .serialize_compressed(&mut auth_proof_bytes_v)
            .unwrap();
        even_verifier
            .transcript()
            .append_message(b"auth-proof", &auth_proof_bytes_v);
        let challenge_h_final_v = even_verifier
            .transcript()
            .challenge_scalar::<F0>(TXN_CHALLENGE_LABEL);

        //  Verify host with challenge
        let (even_tuple, odd_tuple) = proof
            .verify_host_and_return_tuples_with_given_challenge::<_, PallasParams, VestaParams>(
                &challenge_h_final_v,
                even_verifier,
                odd_verifier,
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                None,
                Some((comm_old_v, comm_new_v)),
            )
            .unwrap();
        handle_verification_tuples(even_tuple, odd_tuple, &account_tree_params, None).unwrap();
    }

    #[test]
    fn fee_account_state_transition_invariants() {
        // Pure state-helper check (no proofs): after topup then payment, balance arithmetic is right and pk/asset_id are preserved while rho and randomness are freshly re-sampled each step.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");
        let (_sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());

        let account = new_fee_account::<_, PallasA>(&mut rng, 1, pk, 1000);

        let topped_up = account.get_state_for_topup(25).unwrap();
        assert_eq!(topped_up.balance, account.balance + 25);
        assert_eq!(topped_up.asset_id(), account.asset_id());
        assert_eq!(topped_up.pk, account.pk);
        assert_ne!(topped_up.rho, account.rho);
        assert_ne!(topped_up.randomness, account.randomness);

        let paid = topped_up.get_state_for_payment(10).unwrap();
        assert_eq!(paid.balance, topped_up.balance - 10);
        assert_eq!(paid.asset_id(), topped_up.asset_id());
        assert_eq!(paid.pk, topped_up.pk);
        assert_ne!(paid.rho, topped_up.rho);
        assert_ne!(paid.randomness, topped_up.randomness);
    }

    #[test]
    fn fee_account_state_transition_bounds() {
        // Boundary check on the state helper (no proofs): topup past MAX_FEE_BALANCE errors, and a payment larger than the balance (would underflow) errors.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");
        let (_sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());

        let account_at_max = new_fee_account::<_, PallasA>(&mut rng, 1, pk, MAX_FEE_BALANCE);
        assert_err!(
            account_at_max.get_state_for_topup(1),
            Error::AmountTooLarge(_),
            "Amount is too large"
        );

        let account_small = new_fee_account::<_, PallasA>(&mut rng, 1, pk, 5);
        assert_err!(
            account_small.get_state_for_payment(6),
            Error::AmountTooLarge(_),
            "Amount is too large"
        );
    }

    #[cfg(feature = "ignore_prover_input_sanitation")]
    mod input_sanitation_disabled {
        use super::*;

        #[test]
        fn fee_account_registration_rejects_out_of_range_balance() {
            let mut rng = rand::thread_rng();
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<512>(b"testing");
            let pc_gens = account_tree_params.even_parameters.pc_gens();
            let bp_gens = account_tree_params.even_parameters.bp_gens();
            let params = test_params_for_poseidon2();
            let asset_id = 1;
            let nonce = b"test-nonce";
            let bad_balance = MAX_FEE_BALANCE + 1;

            let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());
            let (account, rho_randomness) = new_fee_account_with_rho_randomness::<_, PallasA>(
                &mut rng,
                asset_id,
                pk_i,
                bad_balance,
                0,
            );
            let account_comm = account.commit(&account_comm_key).unwrap();
            let reg_proof = RegTxnProof::new(
                &mut rng,
                sk_i.0,
                &account,
                account_comm.clone(),
                rho_randomness,
                0,
                nonce,
                account_comm_key.clone(),
                pc_gens,
                bp_gens,
                params,
            )
            .unwrap();

            let res = reg_proof.verify(
                &mut rng,
                &pk_i.0,
                bad_balance,
                asset_id,
                0,
                &account_comm,
                nonce,
                account_comm_key,
                pc_gens,
                bp_gens,
                params,
                None,
            );
            assert!(matches!(res, Err(Error::AmountTooLarge(_))));
        }

        #[test]
        fn fee_topup_rejects_zero_amount() {
            let mut rng = rand::thread_rng();

            const NUM_GENS: usize = 1 << 13;
            const L: usize = 64;
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

            let asset_id = 1;

            let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());
            let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, 1000);
            let account_comm = account.commit(&account_comm_key).unwrap();

            let set = vec![account_comm.0];
            let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                &set,
                &account_tree_params,
                Some(6),
            )
            .unwrap();

            let nonce = b"test-nonce";

            let updated_account = account.get_state_for_topup(0).unwrap();
            let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

            let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
            let root = account_tree.root_node();

            // Proof generation succeeds under ignore_prover_input_sanitation
            let (proof, nullifier) = FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
                &mut rng,
                sk_i.0,
                0,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

            // Verification rejects zero amount
            assert_err!(
                proof.verify(
                    pk_i.0,
                    asset_id,
                    0,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                ),
                Error::ZeroAmount
            );
        }

        #[test]
        fn fee_payment_rejects_zero_amount() {
            let mut rng = rand::thread_rng();

            const NUM_GENS: usize = 1 << 13;
            const L: usize = 64;
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

            let asset_id = 1;

            let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
            let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, 1000);
            let account_comm = account.commit(&account_comm_key).unwrap();

            let set = vec![account_comm.0];
            let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                &set,
                &account_tree_params,
                Some(6),
            )
            .unwrap();

            let nonce = b"a_txn_id,a_payee_id";

            let updated_account = account.get_state_for_payment(0).unwrap();
            let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

            let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
            let root = account_tree.root_node();

            // Proof generation succeeds under ignore_prover_input_sanitation
            let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
                &mut rng,
                0,
                sk.0,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

            // Verification rejects zero amount
            assert_err!(
                proof.verify(
                    asset_id,
                    0,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                ),
                Error::ZeroAmount
            );
        }

        #[test]
        fn increase_balance_more_than_expected_in_topup_txn() {
            // A fee account sends FeeAccountTopupTxnProof but increases the balance more than the expected increase_bal_by amount. This proof should fail
            let mut rng = rand::thread_rng();

            // Setup begins
            const NUM_GENS: usize = 1 << 13; // minimum sufficient power of 2 (for height 4 curve tree)
            const L: usize = 64;
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

            let asset_id = 1;

            // Issuer creates keys
            let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());

            let balance = 1000;
            let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, balance);
            let account_comm = account.commit(&account_comm_key).unwrap();

            // Add fee account commitment in curve tree
            let set = vec![account_comm.0];
            let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                &set,
                &account_tree_params,
                Some(3),
            )
            .unwrap();

            let increase_bal_by = 10;

            let nonce = b"test-nonce";

            // Create updated account but increase balance more than expected
            let mut updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
            updated_account.balance = account.balance + 50; // Add extra on top of the actual increase amount

            let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

            let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
            let root = account_tree.root_node();

            let (proof, nullifier) = FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
                &mut rng,
                sk_i.0,
                increase_bal_by,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

            assert!(
                proof
                    .verify(
                        pk_i.0,
                        asset_id,
                        increase_bal_by,
                        updated_account_comm,
                        nullifier,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                        &mut rng,
                        None,
                    )
                    .is_err()
            );

            let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
            let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
            let verify_result = proof.verify(
                pk_i.0,
                asset_id,
                increase_bal_by,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                Some((&mut rmc_0, &mut rmc_1)),
            );
            let rmc_result = verify_rmc(rmc_0, rmc_1);
            assert!(verify_result.is_err() || rmc_result.is_err());
        }

        #[test]
        fn decrease_balance_less_than_expected_in_payment_txn() {
            // A fee account sends FeePaymentProof but decreases the balance less than the expected fee_amount. This proof should fail
            let mut rng = rand::thread_rng();

            // Setup begins
            const NUM_GENS: usize = 1 << 13; // minimum sufficient power of 2 (for height 4 curve tree)
            const L: usize = 64;
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

            let asset_id = 1;

            // Investor has fee payment account with some balance
            let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
            let balance = 1000;
            let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
            let account_comm = account.commit(&account_comm_key).unwrap();

            let set = vec![account_comm.0];
            let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                &set,
                &account_tree_params,
                Some(3),
            )
            .unwrap();

            let fee_amount = 10;
            let nonce = b"a_txn_id,a_payee_id";

            // Create updated account but decrease balance less than expected
            let mut updated_account = account.get_state_for_payment(fee_amount).unwrap();
            updated_account.balance = account.balance + 5; // Decrease by 5 less than the actual fee amount

            let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

            let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
            let root = account_tree.root_node();

            let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
                &mut rng,
                fee_amount,
                sk.0,
                &account,
                &updated_account,
                updated_account_comm,
                path,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
            )
            .unwrap();

            assert!(
                proof
                    .verify(
                        asset_id,
                        fee_amount,
                        updated_account_comm,
                        nullifier,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                        &mut rng,
                        None,
                    )
                    .is_err()
            );

            let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
            let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
            let verify_result = proof.verify(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut rng,
                Some((&mut rmc_0, &mut rmc_1)),
            );
            let rmc_result = verify_rmc(rmc_0, rmc_1);
            assert!(verify_result.is_err() || rmc_result.is_err());
        }

        #[test]
        fn non_relation_rho_and_randomness_fail_in_payment_txn() {
            // With input sanitation disabled the prover can pick the new rho and randomness freely.
            // The in-circuit relations `rho_new = rho_old * initial_rho` and
            // `randomness_new = randomness_old * initial_randomness` must still reject such proofs.
            let mut rng = rand::thread_rng();

            const NUM_GENS: usize = 1 << 13;
            const L: usize = 64;
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

            let asset_id = 1;
            let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
            let balance = 1000;
            let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
            let account_comm = account.commit(&account_comm_key).unwrap();

            let set = vec![account_comm.0];
            let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                &set,
                &account_tree_params,
                Some(3),
            )
            .unwrap();

            let fee_amount = 10;
            let nonce = b"a_txn_id,a_payee_id";
            let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
            let root = account_tree.root_node();

            let mut assert_rejected = |updated_account: FeeAccountState<PallasA>| {
                let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
                let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
                    &mut rng,
                    fee_amount,
                    sk.0,
                    &account,
                    &updated_account,
                    updated_account_comm,
                    path.clone(),
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                )
                .unwrap();

                let verify_result = proof.verify(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                );
                assert!(
                    verify_result.is_err(),
                    "proof opening the new commitment to a non-relation value must be rejected"
                );

                let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
                let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
                let verify_result = proof.verify(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                );
                let rmc_result = verify_rmc(rmc_0, rmc_1);
                assert!(verify_result.is_err() || rmc_result.is_err());
            };

            // rho_new != rho_old * initial_rho
            let mut bad_rho = account.get_state_for_payment(fee_amount).unwrap();
            bad_rho.rho += F0::from(1u8);
            assert_rejected(bad_rho);

            // randomness_new != randomness_old * initial_randomness
            let mut bad_randomness = account.get_state_for_payment(fee_amount).unwrap();
            bad_randomness.randomness += F0::from(1u8);
            assert_rejected(bad_randomness);
        }

        #[test]
        fn non_relation_rho_and_randomness_fail_in_topup_txn() {
            // Same as above, for the topup verification path.
            let mut rng = rand::thread_rng();

            const NUM_GENS: usize = 1 << 13;
            const L: usize = 64;
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<NUM_GENS>(b"testing");

            let asset_id = 1;
            let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());
            let balance = 1000;
            let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, balance);
            let account_comm = account.commit(&account_comm_key).unwrap();

            let set = vec![account_comm.0];
            let account_tree = CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                &set,
                &account_tree_params,
                Some(3),
            )
            .unwrap();

            let increase_bal_by = 10;
            let nonce = b"test-nonce";
            let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
            let root = account_tree.root_node();

            let mut assert_rejected = |updated_account: FeeAccountState<PallasA>| {
                let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
                let (proof, nullifier) =
                    FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
                        &mut rng,
                        sk_i.0,
                        increase_bal_by,
                        &account,
                        &updated_account,
                        updated_account_comm,
                        path.clone(),
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                    )
                    .unwrap();

                let verify_result = proof.verify(
                    pk_i.0,
                    asset_id,
                    increase_bal_by,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    None,
                );
                assert!(
                    verify_result.is_err(),
                    "proof opening the new commitment to a non-relation value must be rejected"
                );

                let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
                let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
                let verify_result = proof.verify(
                    pk_i.0,
                    asset_id,
                    increase_bal_by,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                );
                let rmc_result = verify_rmc(rmc_0, rmc_1);
                assert!(verify_result.is_err() || rmc_result.is_err());
            };

            // rho_new != rho_old * initial_rho
            let mut bad_rho = account.get_state_for_topup(increase_bal_by).unwrap();
            bad_rho.rho += F0::from(1u8);
            assert_rejected(bad_rho);

            // randomness_new != randomness_old * initial_randomness
            let mut bad_randomness = account.get_state_for_topup(increase_bal_by).unwrap();
            bad_randomness.randomness += F0::from(1u8);
            assert_rejected(bad_randomness);
        }

        #[test]
        fn registration_rejects_rho_or_randomness_not_initial() {
            // The registration proof opens `rho` and `initial_rho` with one response, and the same for
            // the randomness, so a registered state with `rho != initial_rho` is rejected.
            let mut rng = rand::thread_rng();
            let (account_tree_params, account_comm_key, _) = setup_gens_new::<512>(b"testing");
            let pc_gens = account_tree_params.even_parameters.pc_gens();
            let bp_gens = account_tree_params.even_parameters.bp_gens();
            let params = test_params_for_poseidon2();
            let asset_id = 1;
            let balance = 1000;
            let nonce = b"test-nonce";
            let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());

            let (mut bad_rho, rr_1) = new_fee_account_with_rho_randomness::<_, PallasA>(
                &mut rng,
                asset_id,
                pk.clone(),
                balance,
                0,
            );
            bad_rho.rho += F0::from(1u8);
            let (mut bad_randomness, rr_2) = new_fee_account_with_rho_randomness::<_, PallasA>(
                &mut rng,
                asset_id,
                pk.clone(),
                balance,
                0,
            );
            bad_randomness.randomness += F0::from(1u8);

            for (account, rho_randomness) in [(bad_rho, rr_1), (bad_randomness, rr_2)] {
                let comm = account.commit(&account_comm_key).unwrap();
                let proof = RegTxnProof::new(
                    &mut rng,
                    sk.0,
                    &account,
                    comm.clone(),
                    rho_randomness,
                    0,
                    nonce,
                    account_comm_key.clone(),
                    pc_gens,
                    bp_gens,
                    params,
                )
                .unwrap();
                assert!(
                    proof
                        .verify(
                            &mut rng,
                            &pk.0,
                            balance,
                            asset_id,
                            0,
                            &comm,
                            nonce,
                            account_comm_key.clone(),
                            pc_gens,
                            bp_gens,
                            params,
                            None,
                        )
                        .is_err()
                );
            }
        }

        #[cfg(feature = "nightly_mocking_tests")]
        mod mocking_tests {
            use super::*;
            use mocktopus::mocking::{MockResult, Mockable};

            const L: usize = 64;

            fn clear_mocks<CK: AccountCommitmentKeyTrait<PallasA>>(_: &CK) {
                FeeAccountState::<PallasA>::nullifier::<CK>.clear_mock();

                FeeAccountTopupTxnWithoutSkProtocol::<
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                    L,
                >::nullifier_proto
                    .clear_mock();
                FeeAccountTopupTxnWithoutSkProtocol::<
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                    L,
                >::enforce_range_and_init_proto::<rand::rngs::ThreadRng>
                    .clear_mock();

                FeePaymentWithoutCommitmentsProtocol::<
                    L,
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                >::nullifier_proto
                    .clear_mock();
                FeePaymentWithoutCommitmentsProtocol::<
                    L,
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                >::enforce_range_and_init_proto::<rand::rngs::ThreadRng>
                    .clear_mock();
            }

            fn mock_nullifier_for_ck<CK: AccountCommitmentKeyTrait<PallasA>>(
                _: &CK,
                expected_nullifier: PallasA,
            ) {
                FeeAccountState::<PallasA>::nullifier::<CK>
                    .mock_safe(move |_, _| MockResult::Return(expected_nullifier));
            }

            #[test]
            fn split_fee_payment_rejects_host_anchor_not_matching_new_commitment() {
                // The host hashes the device's anchor `anchor_gen * (rand_new_comm + delta)` but its new
                // commitment carries `-rand_new_comm`, so only the anchor relation fails.
                let mut rng = rand::thread_rng();
                for (delta, verifies) in [(F0::from(0u8), true), (F0::rand(&mut rng), false)] {
                    init_host_rand_new_comm_anchor_protocol::<PallasA>.mock_safe(
                        move |rand_new_comm, blinding, anchor_gen| {
                            MockResult::Return((
                                PokDiscreteLogProtocol::init(-rand_new_comm, blinding, &anchor_gen),
                                (anchor_gen * (rand_new_comm + delta)).into_affine(),
                            ))
                        },
                    );
                    assert_eq!(
                        split_payment_with_new_blinding_offset(delta),
                        (verifies, verifies)
                    );
                    init_host_rand_new_comm_anchor_protocol::<PallasA>.clear_mock();
                }
            }

            #[test]
            fn fee_account_topup_txn_with_mocked_rho_fails_verification() {
                // Mock the topup nullifier proof to use a forged rho (so the published nullifier no longer matches the committed account's rho); the verifier must reject the proof.
                let mut rng = rand::thread_rng();

                const NUM_GENS: usize = 1 << 13;
                const L: usize = 64;
                let (account_tree_params, account_comm_key, _) =
                    setup_gens_new::<NUM_GENS>(b"testing");

                let asset_id = 1;
                let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());

                let balance = 1000;
                let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, balance);
                let account_comm = account.commit(&account_comm_key).unwrap();

                let set = vec![account_comm.0];
                let account_tree =
                    CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                        &set,
                        &account_tree_params,
                        Some(3),
                    )
                    .unwrap();

                let increase_bal_by = 10;
                let nonce = b"test-nonce";

                let updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
                let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

                let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
                let root = account_tree.root_node();

                let honest_nullifier =
                    (account_comm_key.current_rho_gen() * account.rho).into_affine();
                let mocked_rho = F0::rand(&mut rng);
                let expected_mocked_nullifier =
                    (account_comm_key.current_rho_gen() * mocked_rho).into_affine();

                mock_nullifier_for_ck(&account_comm_key, expected_mocked_nullifier);
                FeeAccountTopupTxnWithoutSkProtocol::<
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                    L,
                >::nullifier_proto
                    .mock_safe(move |_, rho_blinding, nullifier_gen| {
                        MockResult::Return(PokDiscreteLogProtocol::init(
                            mocked_rho,
                            rho_blinding,
                            nullifier_gen,
                        ))
                    });

                let (proof, nullifier) =
                    FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
                        &mut rng,
                        sk_i.0,
                        increase_bal_by,
                        &account,
                        &updated_account,
                        updated_account_comm,
                        path,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                    )
                    .unwrap();

                assert_eq!(nullifier, expected_mocked_nullifier);
                assert_ne!(nullifier, honest_nullifier);

                assert_err!(
                    proof.verify(
                        pk_i.0,
                        asset_id,
                        increase_bal_by,
                        updated_account_comm,
                        nullifier,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                        &mut rng,
                        None,
                    ),
                    Error::ProofVerificationError(_),
                    "Nullifier verification failed"
                );

                let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
                let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
                let verify_result = proof.verify(
                    pk_i.0,
                    asset_id,
                    increase_bal_by,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                );
                let rmc_result = verify_rmc(rmc_0, rmc_1);
                assert!(verify_result.is_ok());
                assert!(rmc_result.is_err());

                clear_mocks(&account_comm_key);
            }

            #[test]
            fn fee_account_topup_txn_with_mocked_balance_for_range_proof_fails_verification() {
                // Mock the topup so the range proof is fed new_balance+1 instead of the real updated balance; it no longer matches the committed balance and the verifier must reject.
                let mut rng = rand::thread_rng();

                const NUM_GENS: usize = 1 << 13;
                const L: usize = 64;
                let (account_tree_params, account_comm_key, _) =
                    setup_gens_new::<NUM_GENS>(b"testing");

                let asset_id = 1;
                let (sk_i, pk_i) = keygen_sig(&mut rng, account_comm_key.sk_gen());

                let balance = 1000;
                let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk_i, balance);
                let account_comm = account.commit(&account_comm_key).unwrap();

                let set = vec![account_comm.0];
                let account_tree =
                    CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                        &set,
                        &account_tree_params,
                        Some(3),
                    )
                    .unwrap();

                let increase_bal_by = 10;
                let nonce = b"test-nonce";

                let updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
                let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

                let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
                let root = account_tree.root_node();

                let honest_new_balance = updated_account.balance();
                let mocked_new_balance = honest_new_balance + 1;

                FeeAccountTopupTxnWithoutSkProtocol::<
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                    L,
                >::enforce_range_and_init_proto::<rand::rngs::ThreadRng>
                    .mock_safe(move |rng, _balance, new_balance_blinding, even_prover, b, b_blinding| {
                        MockResult::Continue((
                            rng,
                            mocked_new_balance,
                            new_balance_blinding,
                            even_prover,
                            b,
                            b_blinding,
                        ))
                    });

                let (proof, nullifier) =
                    FeeAccountTopupTxnProof::new::<_, PallasParams, VestaParams>(
                        &mut rng,
                        sk_i.0,
                        increase_bal_by,
                        &account,
                        &updated_account,
                        updated_account_comm,
                        path,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                    )
                    .unwrap();

                assert_err!(
                    proof.verify(
                        pk_i.0,
                        asset_id,
                        increase_bal_by,
                        updated_account_comm,
                        nullifier,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                        &mut rng,
                        None,
                    ),
                    Error::ProofVerificationError(_),
                    "Sigma protocol for Bulletproof commitment failed"
                );

                let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
                let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
                let verify_result = proof.verify(
                    pk_i.0,
                    asset_id,
                    increase_bal_by,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                );
                let rmc_result = verify_rmc(rmc_0, rmc_1);
                assert!(verify_result.is_ok());
                assert!(rmc_result.is_err());

                clear_mocks(&account_comm_key);
            }

            #[test]
            fn fee_payment_proof_with_mocked_rho_fails_verification() {
                // Same forged-rho tampering as the topup version, but on FeePaymentProof: the published nullifier is derived from a fake rho, so verification must fail.
                let mut rng = rand::thread_rng();

                const NUM_GENS: usize = 1 << 13;
                const L: usize = 64;
                let (account_tree_params, account_comm_key, _) =
                    setup_gens_new::<NUM_GENS>(b"testing");

                let asset_id = 1;
                let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());

                let balance = 1000;
                let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
                let account_comm = account.commit(&account_comm_key).unwrap();

                let set = vec![account_comm.0];
                let account_tree =
                    CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                        &set,
                        &account_tree_params,
                        Some(3),
                    )
                    .unwrap();

                let fee_amount = 10;
                let nonce = b"a_txn_id,a_payee_id";

                let updated_account = account.get_state_for_payment(fee_amount).unwrap();
                let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

                let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
                let root = account_tree.root_node();

                let honest_nullifier =
                    (account_comm_key.current_rho_gen() * account.rho).into_affine();
                let mocked_rho = F0::rand(&mut rng);
                let expected_mocked_nullifier =
                    (account_comm_key.current_rho_gen() * mocked_rho).into_affine();

                mock_nullifier_for_ck(&account_comm_key, expected_mocked_nullifier);
                FeePaymentWithoutCommitmentsProtocol::<
                    L,
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                >::nullifier_proto
                    .mock_safe(move |_, rho_blinding, nullifier_gen| {
                        MockResult::Return(PokDiscreteLogProtocol::init(
                            mocked_rho,
                            rho_blinding,
                            nullifier_gen,
                        ))
                    });

                let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
                    &mut rng,
                    fee_amount,
                    sk.0,
                    &account,
                    &updated_account,
                    updated_account_comm,
                    path,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                )
                .unwrap();

                assert_eq!(nullifier, expected_mocked_nullifier);
                assert_ne!(nullifier, honest_nullifier);

                assert_err!(
                    proof.verify(
                        asset_id,
                        fee_amount,
                        updated_account_comm,
                        nullifier,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                        &mut rng,
                        None,
                    ),
                    Error::ProofVerificationError(_),
                    "Nullifier verification failed"
                );

                let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
                let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
                let verify_result = proof.verify(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                );
                let rmc_result = verify_rmc(rmc_0, rmc_1);
                assert!(verify_result.is_ok());
                assert!(rmc_result.is_err());

                clear_mocks(&account_comm_key);
            }

            #[test]
            fn fee_payment_proof_with_mocked_balance_for_range_proof_fails_verification() {
                // Like the topup balance-mock but on FeePaymentProof: the range proof gets new_balance+1 instead of the real post-payment balance, so it disagrees with the commitment and verification must fail.
                let mut rng = rand::thread_rng();

                const NUM_GENS: usize = 1 << 13;
                const L: usize = 64;
                let (account_tree_params, account_comm_key, _) =
                    setup_gens_new::<NUM_GENS>(b"testing");

                let asset_id = 1;
                let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());

                let balance = 1000;
                let account = new_fee_account::<_, PallasA>(&mut rng, asset_id, pk, balance);
                let account_comm = account.commit(&account_comm_key).unwrap();

                let set = vec![account_comm.0];
                let account_tree =
                    CurveTree::<L, 1, PallasParameters, VestaParameters>::from_leaves(
                        &set,
                        &account_tree_params,
                        Some(3),
                    )
                    .unwrap();

                let fee_amount = 10;
                let nonce = b"test-nonce";

                let updated_account = account.get_state_for_payment(fee_amount).unwrap();
                let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();

                let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
                let root = account_tree.root_node();

                let honest_new_balance = updated_account.balance();
                let mocked_new_balance = honest_new_balance + 1;

                FeePaymentWithoutCommitmentsProtocol::<
                    L,
                    F0,
                    F1,
                    PallasParameters,
                    VestaParameters,
                >::enforce_range_and_init_proto::<rand::rngs::ThreadRng>
                    .mock_safe(move |rng, _balance, new_balance_blinding, even_prover, b, b_blinding| {
                        MockResult::Continue((
                            rng,
                            mocked_new_balance,
                            new_balance_blinding,
                            even_prover,
                            b,
                            b_blinding,
                        ))
                    });

                let (proof, nullifier) = FeePaymentProof::new::<_, PallasParams, VestaParams>(
                    &mut rng,
                    fee_amount,
                    sk.0,
                    &account,
                    &updated_account,
                    updated_account_comm,
                    path,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                )
                .unwrap();

                assert_err!(
                    proof.verify(
                        asset_id,
                        fee_amount,
                        updated_account_comm,
                        nullifier,
                        &root,
                        nonce,
                        &account_tree_params,
                        account_comm_key.clone(),
                        &mut rng,
                        None,
                    ),
                    Error::ProofVerificationError(_),
                    "Sigma protocol for Bulletproof commitment failed"
                );

                let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut rng));
                let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut rng));
                let verify_result = proof.verify(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                );
                let rmc_result = verify_rmc(rmc_0, rmc_1);
                assert!(verify_result.is_ok());
                assert!(rmc_result.is_err());

                clear_mocks(&account_comm_key);
            }
        }
    }
}
