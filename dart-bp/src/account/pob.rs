use crate::account::{AccountCommitmentKeyTrait, AccountState, AccountStateCommitment};
use crate::dst;
use crate::leg::LegEncryption;
use crate::util::invert_secret_key;
use crate::{
    ACCOUNT_COMMITMENT_LABEL, ASSET_ID_LABEL, BALANCE_LABEL, Error, ID_LABEL, NONCE_LABEL,
    PK_ENC_LABEL, PK_LABEL, TXN_CHALLENGE_LABEL, add_to_transcript, error::Result,
};
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::Zero;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::UniformRand;
use ark_std::collections::BTreeSet;
use ark_std::ops::Neg;
use ark_std::string::ToString;
use ark_std::{format, vec, vec::Vec};
use dock_crypto_utils::transcript::{MerlinTranscript, Transcript};
use polymesh_dart_common::{AssetId, Balance, PendingTxnCounter};
use rand_core::CryptoRngCore;
use schnorr_pok::discrete_log::{PokDiscreteLog, PokDiscreteLogProtocol};
use schnorr_pok::partial::PartialPokDiscreteLog;
use schnorr_pok::{SchnorrChallengeContributor, SchnorrCommitment, SchnorrResponse};

// TODO: PoB can also benefit from RandomizedMultChecker but not doing it for now

pub const COUNTER_LABEL: &'static [u8; 7] = b"counter";
pub const LEGS_LABEL: &'static [u8; 4] = b"legs";
pub const TXN_POB_LABEL: &[u8; 20] = b"proof-of-balance-txn";
pub const PENDING_SENT_AMOUNT_LABEL: &'static [u8; 19] = b"pending_sent_amount";
pub const PENDING_RECV_AMOUNT_LABEL: &'static [u8; 19] = b"pending_recv_amount";

#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct PobWithAuditorProofPartial<G: AffineRepr> {
    /// Carries the commitment to randomness `t` from step 1.
    pub resp_acc: SchnorrResponse<G>,
    pub resp_null: PartialPokDiscreteLog<G>,
    pub nullifier: G,
}

/// This is the proof for doing proof of balance with an auditor. This reveals the ID for proof efficiency as the public key is already revealed.
/// Uses Batch Schnorr protocol from Fig. 2 of [this paper](https://iacr.org/archive/asiacrypt2004/33290273/33290273.pdf)
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct PobWithAuditorProof<G: AffineRepr> {
    pub partial: PobWithAuditorProofPartial<G>,
    pub resp_pk: PokDiscreteLog<G>,
    pub resp_pk_enc: PokDiscreteLog<G>,
}

impl<G: AffineRepr> PobWithAuditorProof<G> {
    pub fn new<R: CryptoRngCore>(
        rng: &mut R,
        sk_aff: &G::ScalarField,
        sk_enc: &G::ScalarField,
        account: &AccountState<G>,
        account_commitment: AccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
    ) -> Result<Self> {
        let transcript = MerlinTranscript::new(TXN_POB_LABEL);
        Self::new_with_given_transcript(
            rng,
            sk_aff,
            sk_enc,
            account,
            account_commitment,
            nonce,
            account_comm_key,
            transcript,
        )
    }

    pub fn new_with_given_transcript<R: CryptoRngCore>(
        rng: &mut R,
        sk_aff: &G::ScalarField,
        sk_enc: &G::ScalarField,
        account: &AccountState<G>,
        account_commitment: AccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        mut transcript: MerlinTranscript,
    ) -> Result<Self> {
        // Need to prove that:
        // 1. sk used in commitment is for the revealed pk
        // 2. sk_enc used in commitment is for the revealed pk_enc
        // 3. nullifier is created from current_rho
        //
        // The prover should share the index of account commitment in tree so verifier can efficiently fetch the commitment and compare. If its not possible then do a membership proof

        let pk_aff = account.pk_aff();
        let pk_enc = account.pk_enc();
        add_to_transcript!(
            transcript,
            NONCE_LABEL,
            nonce,
            ACCOUNT_COMMITMENT_LABEL,
            account_commitment,
            ID_LABEL,
            account.id(),
            PK_LABEL,
            pk_aff,
            PK_ENC_LABEL,
            pk_enc,
            ASSET_ID_LABEL,
            account.asset_id(),
            BALANCE_LABEL,
            account.balance(),
            COUNTER_LABEL,
            account.counter()
        );

        let null_gen = account_comm_key.current_rho_gen();
        let pk_gen = account_comm_key.sk_gen();
        let enc_key_gen = account_comm_key.sk_enc_gen();

        let nullifier = account.nullifier(&account_comm_key);

        let current_rho_blinding = G::ScalarField::rand(rng);

        // For proving relation g_i * rho + g_j * current_rho + g_k * randomness + g_k2 * current_randomness + g_l * sk_enc_inv = C - (pk + pk_enc + g_a * v + g_b * at + g_c * cnt + g_d * id)
        // where C is the account commitment and rho, current_rho, randomness, current_randomness, sk_enc_inv are the witness, rest are instance
        let t_acc = SchnorrCommitment::new(
            &[
                account_comm_key.rho_gen(),
                null_gen,
                account_comm_key.randomness_gen(),
                account_comm_key.current_randomness_gen(),
            ],
            vec![
                G::ScalarField::rand(rng),
                current_rho_blinding,
                G::ScalarField::rand(rng),
                G::ScalarField::rand(rng),
            ],
        );
        let t_null =
            PokDiscreteLogProtocol::init(account.current_rho(), current_rho_blinding, &null_gen);

        let t_pk = PokDiscreteLogProtocol::init(sk_aff.clone(), G::ScalarField::rand(rng), &pk_gen);

        let t_pk_enc =
            PokDiscreteLogProtocol::init(sk_enc.clone(), G::ScalarField::rand(rng), &enc_key_gen);

        t_acc.challenge_contribution(dst::POB_ACC, &mut transcript)?;
        t_null.challenge_contribution(
            &null_gen,
            &nullifier,
            dst::POB_NULLIFIER,
            &mut transcript,
        )?;
        t_pk.challenge_contribution(&pk_gen, &pk_aff, dst::POB_PK, &mut transcript)?;
        t_pk_enc.challenge_contribution(&enc_key_gen, &pk_enc, dst::POB_PK_ENC, &mut transcript)?;

        let challenge = transcript.challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        let resp_acc = t_acc.response(
            &[
                account.rho(),
                account.current_rho(),
                account.randomness(),
                account.current_randomness(),
            ],
            &challenge,
        )?;
        let resp_null = t_null.gen_partial_proof();
        let resp_pk = t_pk.gen_proof(&challenge);
        let resp_pk_enc = t_pk_enc.gen_proof(&challenge);
        Ok(Self {
            partial: PobWithAuditorProofPartial {
                nullifier,
                resp_acc,
                resp_null,
            },
            resp_pk,
            resp_pk_enc,
        })
    }

    pub fn verify(
        &self,
        asset_id: AssetId,
        balance: Balance,
        counter: PendingTxnCounter,
        id: G::ScalarField,
        pk_aff: &G,
        pk_enc: &G,
        account_commitment: AccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
    ) -> Result<()> {
        let transcript = MerlinTranscript::new(TXN_POB_LABEL);
        self.verify_with_given_transcript(
            asset_id,
            balance,
            counter,
            id,
            pk_aff,
            pk_enc,
            account_commitment,
            nonce,
            account_comm_key,
            transcript,
        )
    }

    pub fn verify_with_given_transcript(
        &self,
        asset_id: AssetId,
        balance: Balance,
        counter: PendingTxnCounter,
        id: G::ScalarField,
        pk_aff: &G,
        pk_enc: &G,
        account_commitment: AccountStateCommitment<G>,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        mut transcript: MerlinTranscript,
    ) -> Result<()> {
        add_to_transcript!(
            transcript,
            NONCE_LABEL,
            nonce,
            ACCOUNT_COMMITMENT_LABEL,
            account_commitment,
            ID_LABEL,
            id,
            PK_LABEL,
            pk_aff,
            PK_ENC_LABEL,
            pk_enc,
            ASSET_ID_LABEL,
            asset_id,
            BALANCE_LABEL,
            balance,
            COUNTER_LABEL,
            counter
        );

        let null_gen = account_comm_key.current_rho_gen();
        let pk_gen = account_comm_key.sk_gen();
        let pk_enc_gen = account_comm_key.sk_enc_gen();

        self.partial
            .resp_acc
            .challenge_contribution(dst::POB_ACC, &mut transcript)?;
        self.partial.resp_null.challenge_contribution(
            &null_gen,
            &self.partial.nullifier,
            dst::POB_NULLIFIER,
            &mut transcript,
        )?;
        self.resp_pk
            .challenge_contribution(&pk_gen, &pk_aff, dst::POB_PK, &mut transcript)?;
        self.resp_pk_enc.challenge_contribution(
            &pk_enc_gen,
            &pk_enc,
            dst::POB_PK_ENC,
            &mut transcript,
        )?;

        let challenge = transcript.challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        let y = account_commitment.0.into_group()
            - (pk_aff.into_group()
                + pk_enc.into_group()
                + account_comm_key.balance_gen() * G::ScalarField::from(balance)
                + account_comm_key.counter_gen() * G::ScalarField::from(counter)
                + account_comm_key.asset_id_gen() * G::ScalarField::from(asset_id)
                + account_comm_key.id_gen() * id);
        self.partial.resp_acc.is_valid(
            &[
                account_comm_key.rho_gen(),
                account_comm_key.current_rho_gen(),
                account_comm_key.randomness_gen(),
                account_comm_key.current_randomness_gen(),
            ],
            &y.into_affine(),
            &challenge,
        )?;

        // rho in account matches the one in nullifier
        self.partial
            .resp_null
            .verify(
                &self.partial.nullifier,
                &null_gen,
                &challenge,
                &self.partial.resp_acc.0[1],
            )
            .map_err(|_| {
                Error::ProofVerificationError("Nullifier proof verification failed".to_string())
            })?;

        self.resp_pk
            .verify(&pk_aff, &pk_gen, &challenge)
            .map_err(|_| {
                Error::ProofVerificationError("Public key proof verification failed".to_string())
            })?;

        self.resp_pk_enc
            .verify(&pk_enc, &pk_enc_gen, &challenge)
            .map_err(|_| {
                Error::ProofVerificationError("Public key proof verification failed".to_string())
            })?;
        Ok(())
    }
}

/// This is the proof for doing proof of balance with an arbitrary party. Report section 5.1.11, fig 10
/// This reveals the ID for proof efficiency as the public key is already revealed.
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct PobWithAnyoneProof<G: AffineRepr> {
    pub nullifier: G,
    /// Carries the commitment to randomness `t` from step 1.
    pub resp_acc: SchnorrResponse<G>,
    pub resp_null: PartialPokDiscreteLog<G>,
    pub resp_pk: PokDiscreteLog<G>,
    pub resp_pk_enc: PokDiscreteLog<G>,
    pub resp_enc_key_gen: PokDiscreteLog<G>,
    pub resp_participant: Vec<PartialPokDiscreteLog<G>>,
    /// For proving `ct_participant_prime = S' * sk_enc^{-1}` on `ct_s_prime` / `ct_r_prime`. Shares
    /// the account's `sk_enc^{-1}` response with every other relation.
    pub resp_participant_prime: Vec<PartialPokDiscreteLog<G>>,
    /// For proving correctness of twisted Elgamal ciphertext of asset-id in each leg: `C_{at} - h * at = S[3] * sk_en^{-1}`
    pub resp_asset_id: Vec<Option<PartialPokDiscreteLog<G>>>,
    /// Proving relationship `\sum{C_v} - (\sum{R[2]}) * sk_en^{-1} = h * \sum{v}`
    pub resp_recv_amount: Option<PartialPokDiscreteLog<G>>,
    /// Proving relationship `\sum{C_v} - (\sum{S[2]}) * sk_en^{-1} = h * \sum{v}`
    pub resp_sent_amount: Option<PartialPokDiscreteLog<G>>,
}

impl<G: AffineRepr> PobWithAnyoneProof<G> {
    pub fn new<R: CryptoRngCore>(
        rng: &mut R,
        sk_aff: G::ScalarField,
        sk_enc: G::ScalarField,
        account: &AccountState<G>,
        account_commitment: AccountStateCommitment<G>,
        // Next few fields args can be abstracted in a single argument. Like a map with key as index and value as legs, keys, etc for that index
        legs: Vec<LegEncryption<G>>,
        sender_in_leg_indices: BTreeSet<usize>,
        receiver_in_leg_indices: BTreeSet<usize>,
        pending_sent_amount: Balance,
        pending_recv_amount: Balance,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        enc_gen: G,
    ) -> Result<Self> {
        let transcript = MerlinTranscript::new(TXN_POB_LABEL);
        Self::new_with_given_transcript(
            rng,
            sk_aff,
            sk_enc,
            account,
            account_commitment,
            legs,
            sender_in_leg_indices,
            receiver_in_leg_indices,
            pending_sent_amount,
            pending_recv_amount,
            nonce,
            account_comm_key,
            enc_gen,
            transcript,
        )
    }

    pub fn new_with_given_transcript<R: CryptoRngCore>(
        rng: &mut R,
        sk_aff: G::ScalarField,
        sk_enc: G::ScalarField,
        account: &AccountState<G>,
        account_commitment: AccountStateCommitment<G>,
        // Next few fields args can be abstracted in a single argument. Like a map with key as index and value as legs, keys, etc for that index
        legs: Vec<LegEncryption<G>>,
        sender_in_leg_indices: BTreeSet<usize>,
        receiver_in_leg_indices: BTreeSet<usize>,
        pending_sent_amount: Balance,
        pending_recv_amount: Balance,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        enc_gen: G,
        mut transcript: MerlinTranscript,
    ) -> Result<Self> {
        if legs.len() != (sender_in_leg_indices.len() + receiver_in_leg_indices.len()) {
            return Err(Error::ProofGenerationError(
                "Number of legs and indices for sender and receiver do not match".to_string(),
            ));
        }

        let num_pending_txns = legs.len();
        // Need to prove that:
        // 1. sk used in commitment is for the revealed pk
        // 2. counter equals number of leg encryptions
        // 3. pk has the respective role in each leg
        // 4. asset-id is the given one in all legs
        // 5. sum of amounts in pending send txns equals the given public value
        // 6. sum of amounts in pending receive txns equals the given public value
        // 7. nullifier is created from current_rho of account commitment

        // The prover should share the index of account commitment in tree so verifier can efficiently fetch the commitment and compare.
        // If its not possible then do a membership proof. Prover could hide the commitment by randomizing it with a new blinding (C' = C + B.r')

        // `S` and `R` are the ephemeral publics of sender and receiver in the leg
        // Since asset-id is revealed, for all legs prove `C_{at} - h * at = S[3] * sk_en^{-1}`, here `at` is revealed to the verifier so only 1 witness.
        // Dont need to prove anything about `C_{s, i}, C_{r, i}` since correctness of `S` and `C` had been proved during leg creation
        // For amount relation, `\sum{C_v} - \sum{S[2]} * sk_en^{-1} = h * \sum{v}`
        // For all above i have assumed prover is sender but for receiver, replace `S` with `R`.

        let pk_aff = account.pk_aff();
        let pk_enc = account.pk_enc();
        add_to_transcript!(
            transcript,
            NONCE_LABEL,
            nonce,
            ACCOUNT_COMMITMENT_LABEL,
            account_commitment,
            PENDING_SENT_AMOUNT_LABEL,
            pending_sent_amount,
            PENDING_RECV_AMOUNT_LABEL,
            pending_recv_amount,
            ASSET_ID_LABEL,
            account.asset_id(),
            BALANCE_LABEL,
            account.balance(),
            COUNTER_LABEL,
            account.counter(),
            ID_LABEL,
            account.id(),
            PK_LABEL,
            pk_aff,
            PK_ENC_LABEL,
            pk_enc
        );

        // Add legs separately since it's an array
        for l in &legs {
            transcript.append(LEGS_LABEL, l);
        }

        let nullifier = account.nullifier(&account_comm_key);

        let sk_blinding = G::ScalarField::rand(rng);
        let sk_enc_blinding = G::ScalarField::rand(rng);
        let sk_enc_inv_blinding = G::ScalarField::rand(rng);
        let current_rho_blinding = G::ScalarField::rand(rng);

        let t_acc = SchnorrCommitment::new(
            &[
                account_comm_key.rho_gen(),
                account_comm_key.current_rho_gen(),
                account_comm_key.randomness_gen(),
                account_comm_key.current_randomness_gen(),
            ],
            vec![
                G::ScalarField::rand(rng),
                current_rho_blinding,
                G::ScalarField::rand(rng),
                G::ScalarField::rand(rng),
            ],
        );
        let t_null = PokDiscreteLogProtocol::init(
            account.current_rho(),
            current_rho_blinding,
            &account_comm_key.current_rho_gen(),
        );

        // To prove secret key in account state is same as in public key. This relation ensures that
        // knowledge of secret key is required to do PoB and thus can be removed accordingly
        let t_pk =
            PokDiscreteLogProtocol::init(sk_aff.clone(), sk_blinding, &account_comm_key.sk_gen());

        // To prove secret key in account state is same as in public key
        let t_pk_enc = PokDiscreteLogProtocol::init(
            sk_enc.clone(),
            sk_enc_blinding,
            &account_comm_key.sk_enc_gen(),
        );

        let sk_enc_inv = invert_secret_key(&sk_enc)?;
        let t_enc_key_gen = PokDiscreteLogProtocol::init(*sk_enc_inv, sk_enc_inv_blinding, &pk_enc);

        // For proving correctness of twisted Elgamal ciphertext of asset-id in each leg: `C_{at} - h * at = S[3] * sk_en^{-1}`
        let mut t_asset_id = Vec::with_capacity(num_pending_txns);
        let mut eph_pk_bases_for_asset_id = Vec::with_capacity(num_pending_txns);

        // For proving correctness of twisted Elgamal ciphertext of participant in each leg: `C_s - pk_enc = S[0] * sk_en^{-1}` or `C_r - pk_enc = R[1] * sk_en^{-1}`
        let mut t_participant = Vec::with_capacity(num_pending_txns);

        // `C_s' = S[0]' * sk_en^{-1}` or `C_r' = R[1]' * sk_en^{-1}`, reusing the same `sk_en^{-1}` and blinding
        let mut t_participant_prime = Vec::with_capacity(num_pending_txns);

        // Sum of all C_v where prover is sender
        let mut enc_total_send = G::Group::zero();
        let mut eph_pk_amount_total_send = G::Group::zero();
        // Sum of all C_v where prover is receiver
        let mut enc_total_recv = G::Group::zero();
        let mut eph_pk_amount_total_recv = G::Group::zero();

        for i in 0..num_pending_txns {
            if receiver_in_leg_indices.contains(&i) {
                eph_pk_amount_total_recv +=
                    legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r3.into_group();
                enc_total_recv += legs[i].ct_amount();

                t_participant.push(PokDiscreteLogProtocol::init(
                    *sk_enc_inv,
                    sk_enc_inv_blinding,
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r2,
                ));

                t_participant_prime.push(PokDiscreteLogProtocol::init(
                    *sk_enc_inv,
                    sk_enc_inv_blinding,
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r6,
                ));

                eph_pk_bases_for_asset_id
                    .push(legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r4.clone());
            } else if sender_in_leg_indices.contains(&i) {
                eph_pk_amount_total_send +=
                    legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r3.into_group();
                enc_total_send += legs[i].ct_amount();

                t_participant.push(PokDiscreteLogProtocol::init(
                    *sk_enc_inv,
                    sk_enc_inv_blinding,
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r1,
                ));

                t_participant_prime.push(PokDiscreteLogProtocol::init(
                    *sk_enc_inv,
                    sk_enc_inv_blinding,
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r5,
                ));

                eph_pk_bases_for_asset_id
                    .push(legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r4.clone());
            } else {
                return Err(Error::ProofOfBalanceError(format!(
                    "Could not find index {i} in sent or recv"
                )));
            }

            t_asset_id.push((!legs[i].is_asset_id_revealed()).then(|| {
                PokDiscreteLogProtocol::init(
                    *sk_enc_inv,
                    sk_enc_inv_blinding,
                    eph_pk_bases_for_asset_id[i].as_ref().unwrap(),
                )
            }));
        }

        let eph_pk_amount_total_send = eph_pk_amount_total_send.into_affine();
        let eph_pk_amount_total_recv = eph_pk_amount_total_recv.into_affine();

        // Proving knowledge of sk_en^{-1} in \sum{C_v} - h * \sum{v} = \sum{S[2]} * sk_en^{-1} where prover is sender. \sum{v} is the total sent amount in the legs
        let t_sent_amount = (!sender_in_leg_indices.is_empty()).then(|| {
            PokDiscreteLogProtocol::init(
                *sk_enc_inv,
                sk_enc_inv_blinding,
                &eph_pk_amount_total_send,
            )
        });
        // Proving knowledge of sk_en^{-1} in \sum{C_v} - h * \sum{v} = \sum{R[2]} * sk_en^{-1} where prover is receiver. \sum{v} is the total received amount in the legs
        let t_recv_amount = (!receiver_in_leg_indices.is_empty()).then(|| {
            PokDiscreteLogProtocol::init(
                *sk_enc_inv,
                sk_enc_inv_blinding,
                &eph_pk_amount_total_recv,
            )
        });

        t_acc.challenge_contribution(dst::POB_ACC, &mut transcript)?;
        t_null.challenge_contribution(
            &account_comm_key.current_rho_gen(),
            &nullifier,
            dst::POB_NULLIFIER,
            &mut transcript,
        )?;
        t_pk.challenge_contribution(
            &account_comm_key.sk_gen(),
            &pk_aff,
            dst::POB_PK,
            &mut transcript,
        )?;
        t_pk_enc.challenge_contribution(
            &account_comm_key.sk_enc_gen(),
            &pk_enc,
            dst::POB_PK_ENC,
            &mut transcript,
        )?;
        t_enc_key_gen.challenge_contribution(
            &pk_enc,
            &account_comm_key.sk_enc_gen(),
            dst::POB_ENC_KEY_GEN_INV,
            &mut transcript,
        )?;

        let minus_h_at = enc_gen.into_group().neg() * G::ScalarField::from(account.asset_id());
        let pk_enc_proj = pk_enc.into_group();

        for i in 0..num_pending_txns {
            if receiver_in_leg_indices.contains(&i) {
                t_participant[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r2,
                    &(legs[i].ct_r() - pk_enc_proj).into_affine(),
                    dst::POB_PARTICIPANT_RECV,
                    &mut transcript,
                )?;
                t_participant_prime[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r6,
                    &legs[i].ct_r_prime(),
                    dst::POB_PARTICIPANT_RECV_PRIME,
                    &mut transcript,
                )?;
            } else {
                t_participant[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r1,
                    &(legs[i].ct_s() - pk_enc_proj).into_affine(),
                    dst::POB_PARTICIPANT_SEND,
                    &mut transcript,
                )?;
                t_participant_prime[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r5,
                    &legs[i].ct_s_prime(),
                    dst::POB_PARTICIPANT_SEND_PRIME,
                    &mut transcript,
                )?;
            }

            if let Some(t) = &t_asset_id[i] {
                let y = (legs[i].asset_id_ciphertext().unwrap().into_group() + minus_h_at)
                    .into_affine();
                t.challenge_contribution(
                    eph_pk_bases_for_asset_id[i].as_ref().unwrap(),
                    &y,
                    dst::POB_ASSET_ID,
                    &mut transcript,
                )?;
            }
        }

        if let Some(t) = &t_sent_amount {
            let y = enc_total_send - (enc_gen * G::ScalarField::from(pending_sent_amount));
            t.challenge_contribution(
                &eph_pk_amount_total_send,
                &y.into_affine(),
                dst::POB_SENT_AMOUNT,
                &mut transcript,
            )?;
        }
        if let Some(t) = &t_recv_amount {
            let y = enc_total_recv - (enc_gen * G::ScalarField::from(pending_recv_amount));
            t.challenge_contribution(
                &eph_pk_amount_total_recv,
                &y.into_affine(),
                dst::POB_RECV_AMOUNT,
                &mut transcript,
            )?;
        }

        let challenge = transcript.challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        let resp_acc = t_acc.response(
            &[
                account.rho(),
                account.current_rho(),
                account.randomness(),
                account.current_randomness(),
            ],
            &challenge,
        )?;

        // Response for witness will already be generated in sigma protocol for account commitment
        let resp_null = t_null.gen_partial_proof();

        let resp_pk = t_pk.gen_proof(&challenge);
        let resp_pk_enc = t_pk_enc.gen_proof(&challenge);
        let resp_enc_key_gen = t_enc_key_gen.gen_proof(&challenge);

        let mut resp_participant = Vec::with_capacity(num_pending_txns);
        let mut resp_participant_prime = Vec::with_capacity(num_pending_txns);
        let mut resp_asset_id = Vec::with_capacity(num_pending_txns);
        for ((t_p, t_pp), t_a) in t_participant
            .into_iter()
            .zip(t_participant_prime.into_iter())
            .zip(t_asset_id.into_iter())
        {
            resp_participant.push(t_p.gen_partial_proof());
            resp_participant_prime.push(t_pp.gen_partial_proof());
            resp_asset_id.push(t_a.map(|t| t.gen_partial_proof()));
        }

        let resp_sent_amount = t_sent_amount.map(|t| t.gen_partial_proof());
        let resp_recv_amount = t_recv_amount.map(|t| t.gen_partial_proof());

        Ok(Self {
            nullifier,
            resp_acc,
            resp_null,
            resp_pk,
            resp_pk_enc,
            resp_enc_key_gen,
            resp_participant,
            resp_participant_prime,
            resp_asset_id,
            resp_recv_amount,
            resp_sent_amount,
        })
    }

    pub fn verify(
        &self,
        asset_id: AssetId,
        balance: Balance,
        counter: PendingTxnCounter,
        id: G::ScalarField,
        pk_aff: &G,
        pk_enc: &G,
        account_commitment: AccountStateCommitment<G>,
        legs: Vec<LegEncryption<G>>,
        sender_in_leg_indices: BTreeSet<usize>,
        receiver_in_leg_indices: BTreeSet<usize>,
        pending_sent_amount: Balance,
        pending_recv_amount: Balance,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        enc_gen: G,
    ) -> Result<()> {
        let transcript = MerlinTranscript::new(TXN_POB_LABEL);
        self.verify_with_given_transcript(
            asset_id,
            balance,
            counter,
            id,
            pk_aff,
            pk_enc,
            account_commitment,
            legs,
            sender_in_leg_indices,
            receiver_in_leg_indices,
            pending_sent_amount,
            pending_recv_amount,
            nonce,
            account_comm_key,
            enc_gen,
            transcript,
        )
    }

    /// The calls must first ensure that `legs` are unique per role and actually pending (check their status from chain)
    /// as the following assumes these to be true. A leg whose sender and receiver are both this account is listed
    /// twice, once at an index in `sender_in_leg_indices` and once at an index in `receiver_in_leg_indices`.
    pub fn verify_with_given_transcript(
        &self,
        asset_id: AssetId,
        balance: Balance,
        counter: PendingTxnCounter,
        id: G::ScalarField,
        pk_aff: &G,
        pk_enc: &G,
        account_commitment: AccountStateCommitment<G>,
        legs: Vec<LegEncryption<G>>,
        sender_in_leg_indices: BTreeSet<usize>,
        receiver_in_leg_indices: BTreeSet<usize>,
        pending_sent_amount: Balance,
        pending_recv_amount: Balance,
        nonce: &[u8],
        account_comm_key: impl AccountCommitmentKeyTrait<G>,
        enc_gen: G,
        mut transcript: MerlinTranscript,
    ) -> Result<()> {
        if legs.len() != counter as usize {
            return Err(Error::ProofVerificationError(
                "Number of legs and counter do not match".to_string(),
            ));
        }
        if legs.len() != (sender_in_leg_indices.len() + receiver_in_leg_indices.len()) {
            return Err(Error::ProofVerificationError(
                "Number of legs and indices for sender and receiver do not match".to_string(),
            ));
        }

        if self.resp_asset_id.len() != legs.len() {
            return Err(Error::ProofVerificationError(format!(
                "resp_asset_id length mismatch: expected {}, got {}",
                legs.len(),
                self.resp_asset_id.len()
            )));
        }

        if self.resp_participant.len() != legs.len() {
            return Err(Error::ProofVerificationError(format!(
                "resp_participant length mismatch: expected {}, got {}",
                legs.len(),
                self.resp_participant.len()
            )));
        }

        if self.resp_participant_prime.len() != legs.len() {
            return Err(Error::ProofVerificationError(format!(
                "resp_participant_prime length mismatch: expected {}, got {}",
                legs.len(),
                self.resp_participant_prime.len()
            )));
        }

        if sender_in_leg_indices.len() > 0 {
            if self.resp_sent_amount.is_none() {
                return Err(Error::ProofVerificationError(
                    "No response for sender amount".to_string(),
                ));
            }
        } else {
            if self.resp_sent_amount.is_some() {
                return Err(Error::ProofVerificationError(
                    "Response for sender amount when prover is not a sender".to_string(),
                ));
            }
            if pending_sent_amount > 0 {
                return Err(Error::ProofVerificationError(
                    "Non zero pending_sent_amount when prover is not a sender".to_string(),
                ));
            }
        }

        if receiver_in_leg_indices.len() > 0 {
            if self.resp_recv_amount.is_none() {
                return Err(Error::ProofVerificationError(
                    "No response for receiver amount".to_string(),
                ));
            }
        } else {
            if self.resp_recv_amount.is_some() {
                return Err(Error::ProofVerificationError(
                    "Response for receiver amount when prover is not a receiver".to_string(),
                ));
            }
            if pending_recv_amount > 0 {
                return Err(Error::ProofVerificationError(
                    "Non zero pending_recv_amount when prover is not a receiver".to_string(),
                ));
            }
        }

        let num_pending_txns = legs.len();

        let at = G::ScalarField::from(asset_id);
        let minus_h_at = enc_gen.into_group().neg() * at;

        add_to_transcript!(
            transcript,
            NONCE_LABEL,
            nonce,
            ACCOUNT_COMMITMENT_LABEL,
            account_commitment,
            PENDING_SENT_AMOUNT_LABEL,
            pending_sent_amount,
            PENDING_RECV_AMOUNT_LABEL,
            pending_recv_amount,
            ASSET_ID_LABEL,
            asset_id,
            BALANCE_LABEL,
            balance,
            COUNTER_LABEL,
            counter,
            ID_LABEL,
            id,
            PK_LABEL,
            pk_aff,
            PK_ENC_LABEL,
            pk_enc
        );

        // Add legs separately since it's an array
        for l in &legs {
            transcript.append(LEGS_LABEL, l);
        }

        self.resp_acc
            .challenge_contribution(dst::POB_ACC, &mut transcript)?;
        self.resp_null.challenge_contribution(
            &account_comm_key.current_rho_gen(),
            &self.nullifier,
            dst::POB_NULLIFIER,
            &mut transcript,
        )?;
        self.resp_pk.challenge_contribution(
            &account_comm_key.sk_gen(),
            pk_aff,
            dst::POB_PK,
            &mut transcript,
        )?;
        self.resp_pk_enc.challenge_contribution(
            &account_comm_key.sk_enc_gen(),
            pk_enc,
            dst::POB_PK_ENC,
            &mut transcript,
        )?;
        self.resp_enc_key_gen.challenge_contribution(
            &pk_enc,
            &account_comm_key.sk_enc_gen(),
            dst::POB_ENC_KEY_GEN_INV,
            &mut transcript,
        )?;

        let mut enc_total_send = G::Group::zero();
        let mut enc_total_recv = G::Group::zero();
        let mut eph_pk_amount_total_send = G::Group::zero();
        let mut eph_pk_amount_total_recv = G::Group::zero();

        let mut eph_pk_bases_for_asset_id = Vec::with_capacity(legs.len());
        let mut y_asset_id = Vec::with_capacity(legs.len());

        let mut y_participant = Vec::with_capacity(legs.len());
        let mut y_participant_prime = Vec::with_capacity(legs.len());

        let pk_enc_proj = pk_enc.into_group();

        for i in 0..num_pending_txns {
            if receiver_in_leg_indices.contains(&i) {
                if legs[i].ct_r_prime().is_zero() {
                    return Err(Error::ProofVerificationError(format!(
                        "Leg {i}: ct_participant_prime is identity"
                    )));
                }

                enc_total_recv += legs[i].ct_amount();
                eph_pk_amount_total_recv +=
                    legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r3.into_group();

                y_participant.push(legs[i].ct_r() - pk_enc_proj);
                y_participant_prime.push(legs[i].ct_r_prime().into_group());

                eph_pk_bases_for_asset_id
                    .push(legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r4.clone());
            } else if sender_in_leg_indices.contains(&i) {
                if legs[i].ct_s_prime().is_zero() {
                    return Err(Error::ProofVerificationError(format!(
                        "Leg {i}: ct_participant_prime is identity"
                    )));
                }

                enc_total_send += legs[i].ct_amount();
                eph_pk_amount_total_send +=
                    legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r3.into_group();

                y_participant.push(legs[i].ct_s() - pk_enc_proj);
                y_participant_prime.push(legs[i].ct_s_prime().into_group());

                eph_pk_bases_for_asset_id
                    .push(legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r4.clone());
            } else {
                return Err(Error::ProofOfBalanceError(format!(
                    "Could not find index {i} in sent or recv"
                )));
            }

            if !legs[i].is_asset_id_revealed() {
                if self.resp_asset_id[i].is_none() {
                    return Err(Error::ProofVerificationError(format!(
                        "resp_asset_id absent at leg {i}"
                    )));
                }
                if eph_pk_bases_for_asset_id[i].is_none() {
                    return Err(Error::ProofVerificationError(format!(
                        "Missing asset-id ephemeral key for hidden-asset leg {i}",
                    )));
                }
                let y = legs[i]
                    .asset_id_ciphertext()
                    .map(|ct| (ct.into_group() + minus_h_at).into_affine());
                y_asset_id.push(y);
            } else {
                if let Some(a) = legs[i].asset_id() {
                    if a != asset_id {
                        return Err(Error::ProofVerificationError(format!(
                            "Incorrect asset-id {a} for revealed-asset leg {i}",
                        )));
                    }
                } else {
                    return Err(Error::ProofVerificationError(format!(
                        "Missing asset-id for revealed-asset leg {i}",
                    )));
                }
                y_asset_id.push(None);
            }
        }

        let y_participant = G::Group::normalize_batch(&y_participant);
        let y_participant_prime = G::Group::normalize_batch(&y_participant_prime);

        for i in 0..num_pending_txns {
            if receiver_in_leg_indices.contains(&i) {
                self.resp_participant[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r2,
                    &y_participant[i],
                    dst::POB_PARTICIPANT_RECV,
                    &mut transcript,
                )?;
                self.resp_participant_prime[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r6,
                    &y_participant_prime[i],
                    dst::POB_PARTICIPANT_RECV_PRIME,
                    &mut transcript,
                )?;
            } else {
                self.resp_participant[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r1,
                    &y_participant[i],
                    dst::POB_PARTICIPANT_SEND,
                    &mut transcript,
                )?;
                self.resp_participant_prime[i].challenge_contribution(
                    &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r5,
                    &y_participant_prime[i],
                    dst::POB_PARTICIPANT_SEND_PRIME,
                    &mut transcript,
                )?;
            }

            if !legs[i].is_asset_id_revealed() {
                let resp = self.resp_asset_id[i].as_ref().unwrap();
                let base = eph_pk_bases_for_asset_id[i].as_ref().unwrap();
                let y = y_asset_id[i].as_ref().unwrap();
                resp.challenge_contribution(base, y, dst::POB_ASSET_ID, &mut transcript)?;
            }
        }

        let y_total_send = if let Some(resp) = &self.resp_sent_amount {
            let y_total_send = (enc_total_send
                - (enc_gen * G::ScalarField::from(pending_sent_amount)))
            .into_affine();
            resp.challenge_contribution(
                &eph_pk_amount_total_send.into_affine(),
                &y_total_send,
                dst::POB_SENT_AMOUNT,
                &mut transcript,
            )?;
            Some(y_total_send)
        } else {
            None
        };

        let y_total_recv = if let Some(resp) = &self.resp_recv_amount {
            let y_total_recv = (enc_total_recv
                - (enc_gen * G::ScalarField::from(pending_recv_amount)))
            .into_affine();
            resp.challenge_contribution(
                &eph_pk_amount_total_recv.into_affine(),
                &y_total_recv,
                dst::POB_RECV_AMOUNT,
                &mut transcript,
            )?;
            Some(y_total_recv)
        } else {
            None
        };

        let challenge = transcript.challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        let y = account_commitment.0.into_group()
            - (pk_aff.into_group()
                + pk_enc.into_group()
                + account_comm_key.balance_gen() * G::ScalarField::from(balance)
                + account_comm_key.counter_gen() * G::ScalarField::from(counter)
                + account_comm_key.asset_id_gen() * G::ScalarField::from(asset_id)
                + account_comm_key.id_gen() * id);
        self.resp_acc.is_valid(
            &[
                account_comm_key.rho_gen(),
                account_comm_key.current_rho_gen(),
                account_comm_key.randomness_gen(),
                account_comm_key.current_randomness_gen(),
            ],
            &y.into_affine(),
            &challenge,
        )?;

        // rho in account matches the one in nullifier
        self.resp_null
            .verify(
                &self.nullifier,
                &account_comm_key.current_rho_gen(),
                &challenge,
                &self.resp_acc.0[1],
            )
            .map_err(|_| {
                Error::ProofVerificationError("Nullifier verification failed".to_string())
            })?;

        self.resp_pk
            .verify(pk_aff, &account_comm_key.sk_gen(), &challenge)
            .map_err(|_| {
                Error::ProofVerificationError(
                    "Affirmation public key verification failed".to_string(),
                )
            })?;

        self.resp_pk_enc
            .verify(pk_enc, &account_comm_key.sk_enc_gen(), &challenge)
            .map_err(|_| {
                Error::ProofVerificationError(
                    "Encryption public key verification failed".to_string(),
                )
            })?;

        self.resp_enc_key_gen
            .verify(&account_comm_key.sk_enc_gen(), pk_enc, &challenge)
            .map_err(|_| {
                Error::ProofVerificationError(
                    "Encryption secret key inverse verification failed".to_string(),
                )
            })?;

        let resp_sk_enc_inv = &self.resp_enc_key_gen.response;
        for i in 0..num_pending_txns {
            if receiver_in_leg_indices.contains(&i) {
                self.resp_participant[i]
                    .verify(
                        &y_participant[i],
                        &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r2,
                        &challenge,
                        &resp_sk_enc_inv,
                    )
                    .map_err(|_| {
                        Error::ProofVerificationError(format!(
                            "Receiver verification failed for leg {i}"
                        ))
                    })?;
                self.resp_participant_prime[i]
                    .verify(
                        &y_participant_prime[i],
                        &legs[i].leg_enc_core_and_eph_keys.eph_pk_r.r6,
                        &challenge,
                        &resp_sk_enc_inv,
                    )
                    .map_err(|_| {
                        Error::ProofVerificationError(format!(
                            "Receiver prime verification failed for leg {i}"
                        ))
                    })?;
            } else {
                self.resp_participant[i]
                    .verify(
                        &y_participant[i],
                        &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r1,
                        &challenge,
                        &resp_sk_enc_inv,
                    )
                    .map_err(|_| {
                        Error::ProofVerificationError(format!(
                            "Sender verification failed for leg {i}"
                        ))
                    })?;
                self.resp_participant_prime[i]
                    .verify(
                        &y_participant_prime[i],
                        &legs[i].leg_enc_core_and_eph_keys.eph_pk_s.r5,
                        &challenge,
                        &resp_sk_enc_inv,
                    )
                    .map_err(|_| {
                        Error::ProofVerificationError(format!(
                            "Sender prime verification failed for leg {i}"
                        ))
                    })?;
            }

            if !legs[i].is_asset_id_revealed() {
                let resp = self.resp_asset_id[i].as_ref().unwrap();
                let base = eph_pk_bases_for_asset_id[i].as_ref().unwrap();
                let y = y_asset_id[i].as_ref().unwrap();

                resp.verify(y, base, &challenge, resp_sk_enc_inv)
                    .map_err(|_| {
                        Error::ProofVerificationError(format!(
                            "Asset-id verification failed for leg {i}"
                        ))
                    })?;
            }
        }

        if let Some(resp) = &self.resp_sent_amount {
            resp.verify(
                &y_total_send.unwrap(),
                &eph_pk_amount_total_send.into_affine(),
                &challenge,
                resp_sk_enc_inv,
            )
            .map_err(|_| {
                Error::ProofVerificationError("resp_sent_amount verification failed".to_string())
            })?;
        }

        if let Some(resp) = &self.resp_recv_amount {
            resp.verify(
                &y_total_recv.unwrap(),
                &eph_pk_amount_total_recv.into_affine(),
                &challenge,
                resp_sk_enc_inv,
            )
            .map_err(|_| {
                Error::ProofVerificationError("resp_recv_amount verification failed".to_string())
            })?;
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::account_registration::tests::{new_account, setup_comm_key};
    use crate::keys::{keygen_enc, keygen_sig};
    use crate::leg::tests::setup_keys;
    use crate::leg::{AssetIdEncryption, Leg, LegEncConfig, LegEncCoreAndEphKeys, PartyVisibility};
    use crate::test_utils::crafted_party_point_leg;
    use std::time::Instant;

    type PallasA = ark_pallas::Affine;
    type PallasFr = ark_pallas::Fr;

    #[test]
    fn pob_with_auditor_as_verifier() {
        // Prove the account's balance/counter to the auditor (who already knows the pubkey, so asset id is
        // revealed); no pending legs involved, just the bare account-commitment opening.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");

        let asset_id = 1;

        let (sk, pk) = keygen_sig(&mut rng, account_comm_key.sk_gen());
        let enc_key_gen = account_comm_key.sk_enc_gen();
        let (sk_enc, pk_enc) = keygen_enc(&mut rng, enc_key_gen);
        // Account exists with some balance and pending txns
        let id = PallasFr::rand(&mut rng);
        let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_enc, id.clone());
        account.balance = 1000;
        account.counter = 7;
        let account_comm = account.commit(account_comm_key.clone()).unwrap();

        let nonce = b"test-nonce";

        let proof = PobWithAuditorProof::new(
            &mut rng,
            &sk.0,
            &sk_enc.0,
            &account,
            account_comm.clone(),
            nonce,
            account_comm_key.clone(),
        )
        .unwrap();

        proof
            .verify(
                asset_id,
                account.balance,
                account.counter,
                id,
                &pk.0,
                &pk_enc.0,
                account_comm,
                nonce,
                account_comm_key,
            )
            .unwrap();
    }

    #[test]
    fn pob_with_anyone() {
        let test_with_amount = |amount: u64| {
            // Prove balance to an arbitrary verifier while reconciling 20 pending legs (alternating sender/
            // receiver), all with the default leg-enc config so every asset id stays hidden.
            let mut rng = rand::thread_rng();

            let account_comm_key = setup_comm_key(b"testing");

            let enc_key_gen = account_comm_key.sk_enc_gen();
            let enc_gen = PallasA::rand(&mut rng);

            let (((sk, pk), (sk_e, pk_e)), (_, (_, pk_e_other)), ((_, _), (_, pk_a_e))) =
                setup_keys(&mut rng, account_comm_key.sk_gen(), enc_key_gen);

            let asset_id = 1;
            let num_pending_txns = 20;

            // Account exists with some balance and pending txns
            let id = PallasFr::rand(&mut rng);
            let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id.clone());
            account.balance = 1000000;
            account.counter = num_pending_txns;
            let account_comm = account.commit(account_comm_key.clone()).unwrap();

            // Create some legs as pending transfers
            let mut legs = vec![];
            // Set this amount in each leg. Just for testing, in practice it could be different
            let mut pending_sent_amount = 0u64;
            let mut pending_recv_amount = 0u64;
            let mut sender_in_leg_indices = BTreeSet::new();
            let mut receiver_in_leg_indices = BTreeSet::new();
            for i in 0..num_pending_txns as usize {
                // for odd i, account is sender, for even i, its receiver
                let leg_enc = if i % 2 == 0 {
                    pending_recv_amount += amount;
                    receiver_in_leg_indices.insert(i);
                    let leg = Leg::new(
                        pk_e_other.0,
                        pk_e.0,
                        amount,
                        asset_id,
                        vec![pk_a_e.0],
                        vec![],
                        vec![],
                    )
                    .unwrap();
                    let (leg_enc, _) = leg
                        .encrypt(&mut rng, LegEncConfig::default(), enc_key_gen, enc_gen)
                        .unwrap();
                    leg_enc
                } else {
                    pending_sent_amount += amount;
                    sender_in_leg_indices.insert(i);
                    let leg = Leg::new(
                        pk_e.0,
                        pk_e_other.0,
                        amount,
                        asset_id,
                        vec![pk_a_e.0],
                        vec![],
                        vec![],
                    )
                    .unwrap();
                    let (leg_enc, _) = leg
                        .encrypt(&mut rng, LegEncConfig::default(), enc_key_gen, enc_gen)
                        .unwrap();
                    leg_enc
                };
                legs.push(leg_enc);
            }

            let nonce = b"test-nonce";

            let clock = Instant::now();

            let proof = PobWithAnyoneProof::new(
                &mut rng,
                sk.0,
                sk_e.0,
                &account,
                account_comm.clone(),
                legs.clone(),
                sender_in_leg_indices.clone(),
                receiver_in_leg_indices.clone(),
                pending_sent_amount,
                pending_recv_amount,
                nonce,
                account_comm_key.clone(),
                enc_gen,
            )
            .unwrap();

            let prover_time = clock.elapsed();

            let clock = Instant::now();

            proof
                .verify(
                    asset_id,
                    account.balance,
                    account.counter,
                    id,
                    &pk.0,
                    &pk_e.0,
                    account_comm,
                    legs,
                    sender_in_leg_indices.clone(),
                    receiver_in_leg_indices.clone(),
                    pending_sent_amount,
                    pending_recv_amount,
                    nonce,
                    account_comm_key,
                    enc_gen,
                )
                .unwrap();

            let verifier_time = clock.elapsed();

            log::info!("For {num_pending_txns} pending txns");
            log::info!("total proof size = {}", proof.compressed_size());
            log::info!(
                "total prover time = {:?}, total verifier time = {:?}",
                prover_time,
                verifier_time
            );
        };

        for amount in [10, 0] {
            test_with_amount(amount);
        }
    }

    #[test]
    fn pob_with_anyone_revealed_asset_id() {
        // Like pob_with_anyone, but a mix of legs: every 4th uses reveal_asset_id config (asset id public)
        // while the rest stay hidden, exercising both paths in one proof.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");

        let enc_key_gen = account_comm_key.sk_enc_gen();
        let enc_gen = PallasA::rand(&mut rng);

        let (((sk, pk), (sk_e, pk_e)), ((_, _), (_, pk_e_other)), ((_, _), (_, pk_a_e))) =
            setup_keys(&mut rng, account_comm_key.sk_gen(), enc_key_gen);

        let asset_id = 1;
        let num_pending_txns = 20;

        let id = PallasFr::rand(&mut rng);
        let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id.clone());
        account.balance = 1000000;
        account.counter = num_pending_txns;
        let account_comm = account.commit(account_comm_key.clone()).unwrap();

        let mut legs = vec![];
        let amount = 10u64;
        let mut pending_sent_amount = 0u64;
        let mut pending_recv_amount = 0u64;
        let mut sender_in_leg_indices = BTreeSet::new();
        let mut receiver_in_leg_indices = BTreeSet::new();
        for i in 0..num_pending_txns as usize {
            let leg_enc = if i % 2 == 0 {
                pending_recv_amount += amount;
                receiver_in_leg_indices.insert(i);
                let leg = Leg::new(
                    pk_e_other.0,
                    pk_e.0,
                    amount,
                    asset_id,
                    vec![pk_a_e.0],
                    vec![],
                    vec![],
                )
                .unwrap();
                let config = if i % 4 == 0 {
                    LegEncConfig {
                        visibility: PartyVisibility::FullVisibility,
                        reveal_asset_id: true,
                    }
                } else {
                    LegEncConfig::default()
                };
                let (leg_enc, _) = leg.encrypt(&mut rng, config, enc_key_gen, enc_gen).unwrap();
                leg_enc
            } else {
                pending_sent_amount += amount;
                sender_in_leg_indices.insert(i);
                let leg = Leg::new(
                    pk_e.0,
                    pk_e_other.0,
                    amount,
                    asset_id,
                    vec![pk_a_e.0],
                    vec![],
                    vec![],
                )
                .unwrap();
                let config = if i % 4 == 1 {
                    LegEncConfig {
                        visibility: PartyVisibility::FullVisibility,
                        reveal_asset_id: true,
                    }
                } else {
                    LegEncConfig::default()
                };
                let (leg_enc, _) = leg.encrypt(&mut rng, config, enc_key_gen, enc_gen).unwrap();
                leg_enc
            };
            legs.push(leg_enc);
        }

        let nonce = b"test-nonce";

        let clock = Instant::now();

        let proof = PobWithAnyoneProof::new(
            &mut rng,
            sk.0,
            sk_e.0,
            &account,
            account_comm.clone(),
            legs.clone(),
            sender_in_leg_indices.clone(),
            receiver_in_leg_indices.clone(),
            pending_sent_amount,
            pending_recv_amount,
            nonce,
            account_comm_key.clone(),
            enc_gen,
        )
        .unwrap();

        let prover_time = clock.elapsed();

        let clock = Instant::now();

        proof
            .verify(
                asset_id,
                account.balance,
                account.counter,
                id,
                &pk.0,
                &pk_e.0,
                account_comm,
                legs.clone(),
                sender_in_leg_indices.clone(),
                receiver_in_leg_indices.clone(),
                pending_sent_amount,
                pending_recv_amount,
                nonce,
                account_comm_key.clone(),
                enc_gen,
            )
            .unwrap();

        let verifier_time = clock.elapsed();

        println!("For {num_pending_txns} pending txns");
        println!("total proof size = {}", proof.compressed_size());
        println!(
            "total prover time = {:?}, total verifier time = {:?}",
            prover_time, verifier_time
        );

        // Change asset-id in one of the revealed legs
        legs[0].leg_enc_core_and_eph_keys.core.ct_asset_id =
            AssetIdEncryption::Revealed(asset_id + 1);
        assert!(
            proof
                .verify(
                    asset_id,
                    account.balance,
                    account.counter,
                    id,
                    &pk.0,
                    &pk_e.0,
                    account_comm,
                    legs,
                    sender_in_leg_indices,
                    receiver_in_leg_indices,
                    pending_sent_amount,
                    pending_recv_amount,
                    nonce,
                    account_comm_key,
                    enc_gen,
                )
                .is_err()
        );
    }

    #[test]
    fn pob_with_anyone_missing_resp_asset_id_on_hidden_leg_fails() {
        // All legs are hidden-asset-id, so each needs an asset-id response; nulling resp_asset_id[0]
        // (dropping it for a hidden leg) must make verification reject.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");

        let enc_key_gen = account_comm_key.sk_enc_gen();
        let enc_gen = PallasA::rand(&mut rng);

        let (((sk, pk), (sk_e, pk_e)), (_, (_, pk_e_other)), ((_, _), (_, pk_a_e))) =
            setup_keys(&mut rng, account_comm_key.sk_gen(), enc_key_gen);

        let asset_id = 1;
        let num_pending_txns = 10;

        let id = PallasFr::rand(&mut rng);
        let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id);
        account.balance = 1000000;
        account.counter = num_pending_txns;
        let account_comm = account.commit(account_comm_key.clone()).unwrap();

        let mut legs = vec![];
        let amount = 10u64;
        let mut pending_sent_amount = 0u64;
        let mut pending_recv_amount = 0u64;
        let mut sender_in_leg_indices = BTreeSet::new();
        let mut receiver_in_leg_indices = BTreeSet::new();
        for i in 0..num_pending_txns as usize {
            let leg_enc = if i % 2 == 0 {
                pending_recv_amount += amount;
                receiver_in_leg_indices.insert(i);
                let leg = Leg::new(
                    pk_e_other.0,
                    pk_e.0,
                    amount,
                    asset_id,
                    vec![pk_a_e.0],
                    vec![],
                    vec![],
                )
                .unwrap();
                let (leg_enc, _) = leg
                    .encrypt(&mut rng, LegEncConfig::default(), enc_key_gen, enc_gen)
                    .unwrap();
                leg_enc
            } else {
                pending_sent_amount += amount;
                sender_in_leg_indices.insert(i);
                let leg = Leg::new(
                    pk_e.0,
                    pk_e_other.0,
                    amount,
                    asset_id,
                    vec![pk_a_e.0],
                    vec![],
                    vec![],
                )
                .unwrap();
                let (leg_enc, _) = leg
                    .encrypt(&mut rng, LegEncConfig::default(), enc_key_gen, enc_gen)
                    .unwrap();
                leg_enc
            };
            legs.push(leg_enc);
        }

        let nonce = b"test-nonce";

        let mut proof = PobWithAnyoneProof::new(
            &mut rng,
            sk.0,
            sk_e.0,
            &account,
            account_comm.clone(),
            legs.clone(),
            sender_in_leg_indices.clone(),
            receiver_in_leg_indices.clone(),
            pending_sent_amount,
            pending_recv_amount,
            nonce,
            account_comm_key.clone(),
            enc_gen,
        )
        .unwrap();

        // All legs are hidden-asset-id with default config; dropping one response should fail.
        proof.resp_asset_id[0] = None;

        assert!(
            proof
                .verify(
                    asset_id,
                    account.balance,
                    account.counter,
                    account.id,
                    &pk.0,
                    &pk_e.0,
                    account_comm,
                    legs,
                    sender_in_leg_indices,
                    receiver_in_leg_indices,
                    pending_sent_amount,
                    pending_recv_amount,
                    nonce,
                    account_comm_key,
                    enc_gen,
                )
                .is_err()
        );
    }

    #[test]
    fn pob_with_anyone_resp_len_mismatch_fails() {
        // Popping one entry off resp_asset_id, resp_participant or resp_participant_prime makes its
        // length no longer match the number of legs; verification must reject on the length-mismatch check.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");

        let enc_key_gen = account_comm_key.sk_enc_gen();
        let enc_gen = PallasA::rand(&mut rng);

        let (((sk, pk), (sk_e, pk_e)), (_, (_, pk_e_other)), ((_, _), (_, pk_a_e))) =
            setup_keys(&mut rng, account_comm_key.sk_gen(), enc_key_gen);

        let asset_id = 1;
        let num_pending_txns = 6;

        let id = PallasFr::rand(&mut rng);
        let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id);
        account.balance = 1000000;
        account.counter = num_pending_txns;
        let account_comm = account.commit(account_comm_key.clone()).unwrap();

        let mut legs = vec![];
        let amount = 10u64;
        let mut pending_sent_amount = 0u64;
        let mut pending_recv_amount = 0u64;
        let mut sender_in_leg_indices = BTreeSet::new();
        let mut receiver_in_leg_indices = BTreeSet::new();
        for i in 0..num_pending_txns as usize {
            let leg_enc = if i % 2 == 0 {
                pending_recv_amount += amount;
                receiver_in_leg_indices.insert(i);
                let leg = Leg::new(
                    pk_e_other.0,
                    pk_e.0,
                    amount,
                    asset_id,
                    vec![pk_a_e.0],
                    vec![],
                    vec![],
                )
                .unwrap();
                let (leg_enc, _) = leg
                    .encrypt(&mut rng, LegEncConfig::default(), enc_key_gen, enc_gen)
                    .unwrap();
                leg_enc
            } else {
                pending_sent_amount += amount;
                sender_in_leg_indices.insert(i);
                let leg = Leg::new(
                    pk_e.0,
                    pk_e_other.0,
                    amount,
                    asset_id,
                    vec![pk_a_e.0],
                    vec![],
                    vec![],
                )
                .unwrap();
                let (leg_enc, _) = leg
                    .encrypt(&mut rng, LegEncConfig::default(), enc_key_gen, enc_gen)
                    .unwrap();
                leg_enc
            };
            legs.push(leg_enc);
        }

        let nonce = b"test-nonce";

        let mut proof = PobWithAnyoneProof::new(
            &mut rng,
            sk.0,
            sk_e.0,
            &account,
            account_comm.clone(),
            legs.clone(),
            sender_in_leg_indices.clone(),
            receiver_in_leg_indices.clone(),
            pending_sent_amount,
            pending_recv_amount,
            nonce,
            account_comm_key.clone(),
            enc_gen,
        )
        .unwrap();

        let mut proof_participant = proof.clone();
        proof_participant.resp_participant.pop();
        assert!(
            proof_participant
                .verify(
                    asset_id,
                    account.balance,
                    account.counter,
                    account.id,
                    &pk.0,
                    &pk_e.0,
                    account_comm.clone(),
                    legs.clone(),
                    sender_in_leg_indices.clone(),
                    receiver_in_leg_indices.clone(),
                    pending_sent_amount,
                    pending_recv_amount,
                    nonce,
                    account_comm_key.clone(),
                    enc_gen,
                )
                .is_err()
        );

        let mut proof_participant_prime = proof.clone();
        proof_participant_prime.resp_participant_prime.pop();
        assert!(
            proof_participant_prime
                .verify(
                    asset_id,
                    account.balance,
                    account.counter,
                    account.id,
                    &pk.0,
                    &pk_e.0,
                    account_comm.clone(),
                    legs.clone(),
                    sender_in_leg_indices.clone(),
                    receiver_in_leg_indices.clone(),
                    pending_sent_amount,
                    pending_recv_amount,
                    nonce,
                    account_comm_key.clone(),
                    enc_gen,
                )
                .is_err()
        );

        proof.resp_asset_id.pop();

        assert!(
            proof
                .verify(
                    asset_id,
                    account.balance,
                    account.counter,
                    account.id,
                    &pk.0,
                    &pk_e.0,
                    account_comm,
                    legs,
                    sender_in_leg_indices,
                    receiver_in_leg_indices,
                    pending_sent_amount,
                    pending_recv_amount,
                    nonce,
                    account_comm_key,
                    enc_gen,
                )
                .is_err()
        );
    }

    #[test]
    fn pob_with_anyone_no_pending_legs() {
        // Account with zero pending legs (counter = 0). The honest proof carries pending_sent =
        // pending_recv = 0 and verifies. A proof claiming a nonzero pending_sent, a nonzero pending_recv,
        // a nonzero pending_recv, or a nonempty sender/receiver index set while disclosing no legs must
        // be rejected.
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");
        let enc_key_gen = account_comm_key.sk_enc_gen();
        let enc_gen = PallasA::rand(&mut rng);

        let (((sk, pk), (sk_e, pk_e)), _, _) =
            setup_keys(&mut rng, account_comm_key.sk_gen(), enc_key_gen);

        let asset_id = 1;
        let id = PallasFr::rand(&mut rng);
        let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id);
        account.balance = 1000;
        account.counter = 0;
        let account_comm = account.commit(account_comm_key.clone()).unwrap();

        let nonce = b"test-nonce";

        let build = |rng: &mut rand::rngs::ThreadRng, sent: u64, recv: u64| {
            PobWithAnyoneProof::new(
                rng,
                sk.0,
                sk_e.0,
                &account,
                account_comm.clone(),
                vec![],
                BTreeSet::new(),
                BTreeSet::new(),
                sent,
                recv,
                nonce,
                account_comm_key.clone(),
                enc_gen,
            )
            .unwrap()
        };

        let verify = |proof: &PobWithAnyoneProof<PallasA>,
                      sender: BTreeSet<usize>,
                      receiver: BTreeSet<usize>,
                      sent: u64,
                      recv: u64| {
            proof.verify(
                asset_id,
                account.balance,
                account.counter,
                id,
                &pk.0,
                &pk_e.0,
                account_comm.clone(),
                vec![],
                sender,
                receiver,
                sent,
                recv,
                nonce,
                account_comm_key.clone(),
                enc_gen,
            )
        };

        // Honest: no pending legs, both amounts zero
        let honest = build(&mut rng, 0, 0);
        verify(&honest, BTreeSet::new(), BTreeSet::new(), 0, 0).unwrap();

        // Nonzero pending_sent_amount
        let bad_sent = build(&mut rng, 999, 0);
        assert!(verify(&bad_sent, BTreeSet::new(), BTreeSet::new(), 999, 0).is_err());

        // Nonzero pending_recv_amount
        let bad_recv = build(&mut rng, 0, 999);
        assert!(verify(&bad_recv, BTreeSet::new(), BTreeSet::new(), 0, 999).is_err());

        // Claiming a sender leg index while disclosing no legs
        assert!(verify(&honest, BTreeSet::from([0usize]), BTreeSet::new(), 0, 0).is_err());

        // Claiming a receiver leg index while disclosing no legs
        assert!(verify(&honest, BTreeSet::new(), BTreeSet::from([0usize]), 0, 0).is_err());
    }

    /// Proves and verifies a PoB for an account that is the chosen party of one pending leg, made by
    /// `crafted_party_point_leg` when `malicious` and honestly otherwise. The account's key opens the
    /// leg to a different amount. `tamper` changes the leg before proving.
    fn pob_with_party_point_leg(
        is_sender: bool,
        reveal_asset_id: bool,
        malicious: bool,
        tamper: impl Fn(&mut LegEncCoreAndEphKeys<PallasA>),
    ) -> Result<()> {
        const PENDING_AMOUNT: Balance = 10;
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");
        let enc_key_gen = account_comm_key.sk_enc_gen();
        let enc_gen = PallasA::rand(&mut rng);

        let (((sk, pk), (sk_e, pk_e)), (_, (_, pk_e_other)), ((_, _), (_, pk_a_e))) =
            setup_keys(&mut rng, account_comm_key.sk_gen(), enc_key_gen);

        let asset_id = 1;
        let id = PallasFr::rand(&mut rng);
        let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id);
        account.balance = 1000;
        account.counter = 1;
        let account_comm = account.commit(account_comm_key.clone()).unwrap();

        let mut leg_enc = if malicious {
            let leg_asset_id = if reveal_asset_id {
                asset_id
            } else {
                asset_id + 1
            };
            crafted_party_point_leg(
                &mut rng,
                is_sender,
                sk_e.0,
                pk_e_other.0,
                vec![pk_a_e.0],
                1000,
                leg_asset_id,
                PENDING_AMOUNT,
                asset_id,
                reveal_asset_id,
                enc_key_gen,
                enc_gen,
            )
            .1
        } else {
            let (sender_pk, receiver_pk) = if is_sender {
                (pk_e.0, pk_e_other.0)
            } else {
                (pk_e_other.0, pk_e.0)
            };
            let leg = Leg::new(
                sender_pk,
                receiver_pk,
                PENDING_AMOUNT,
                asset_id,
                vec![pk_a_e.0],
                vec![],
                vec![],
            )
            .unwrap();
            let cfg = LegEncConfig {
                visibility: PartyVisibility::FullVisibility,
                reveal_asset_id,
            };
            leg.encrypt(&mut rng, cfg, enc_key_gen, enc_gen).unwrap().0
        };
        tamper(&mut leg_enc.leg_enc_core_and_eph_keys);

        let (sender_in_leg_indices, receiver_in_leg_indices, sent, recv) = if is_sender {
            (BTreeSet::from([0]), BTreeSet::new(), PENDING_AMOUNT, 0)
        } else {
            (BTreeSet::new(), BTreeSet::from([0]), 0, PENDING_AMOUNT)
        };
        let nonce = b"test-nonce";

        // The prover accepts the crafted point
        let proof = PobWithAnyoneProof::new(
            &mut rng,
            sk.0,
            sk_e.0,
            &account,
            account_comm.clone(),
            vec![leg_enc.clone()],
            sender_in_leg_indices.clone(),
            receiver_in_leg_indices.clone(),
            sent,
            recv,
            nonce,
            account_comm_key.clone(),
            enc_gen,
        )
        .unwrap();

        proof.verify(
            asset_id,
            account.balance,
            account.counter,
            id,
            &pk.0,
            &pk_e.0,
            account_comm,
            vec![leg_enc],
            sender_in_leg_indices,
            receiver_in_leg_indices,
            sent,
            recv,
            nonce,
            account_comm_key,
            enc_gen,
        )
    }

    #[test]
    fn pob_with_anyone_rejects_crafted_party_point() {
        // Only the second participant relation rejects the crafted point
        for is_sender in [true, false] {
            for reveal_asset_id in [true, false] {
                pob_with_party_point_leg(is_sender, reveal_asset_id, false, |_| {}).unwrap();
                let msg = if is_sender {
                    "Sender prime verification failed"
                } else {
                    "Receiver prime verification failed"
                };
                assert_err!(
                    pob_with_party_point_leg(is_sender, reveal_asset_id, true, |_| {}),
                    Error::ProofVerificationError(_),
                    msg
                );
            }
        }
    }

    #[test]
    fn pob_with_anyone_rejects_identity_participant_prime_ct() {
        // With `r_5 = 0` or `r_6 = 0` both prime points are identity and the second participant
        // relation holds for the crafted point
        for is_sender in [true, false] {
            for reveal_asset_id in [true, false] {
                assert_err!(
                    pob_with_party_point_leg(is_sender, reveal_asset_id, true, |k| {
                        if is_sender {
                            k.core.ct_s_prime = PallasA::zero();
                            k.eph_pk_s.r5 = PallasA::zero();
                        } else {
                            k.core.ct_r_prime = PallasA::zero();
                            k.eph_pk_r.r6 = PallasA::zero();
                        }
                    }),
                    Error::ProofVerificationError(_),
                    "ct_participant_prime is identity"
                );
            }
        }
    }

    #[test]
    fn pob_with_anyone_same_sender_and_receiver_leg() {
        let mut rng = rand::thread_rng();

        let account_comm_key = setup_comm_key(b"testing");

        let enc_key_gen = account_comm_key.sk_enc_gen();
        let enc_gen = PallasA::rand(&mut rng);

        let (((sk, pk), (sk_e, pk_e)), ((_, _), (_, pk_e_other)), ((_, _), (_, pk_a_e))) =
            setup_keys(&mut rng, account_comm_key.sk_gen(), enc_key_gen);

        let asset_id = 1;
        let (recv_amount, sent_amount, self_amount) = (10u64, 20u64, 30u64);
        let nonce = b"test-nonce";

        for config in [
            LegEncConfig::default(),
            LegEncConfig {
                visibility: PartyVisibility::FullVisibility,
                reveal_asset_id: true,
            },
        ] {
            let encrypt = |rng: &mut _, s: PallasA, r: PallasA, amount: u64| {
                Leg::new(s, r, amount, asset_id, vec![pk_a_e.0], vec![], vec![])
                    .unwrap()
                    .encrypt(rng, config.clone(), enc_key_gen, enc_gen)
                    .unwrap()
                    .0
            };
            let recv_leg = encrypt(&mut rng, pk_e_other.0, pk_e.0, recv_amount);
            let sent_leg = encrypt(&mut rng, pk_e.0, pk_e_other.0, sent_amount);
            let self_leg = encrypt(&mut rng, pk_e.0, pk_e.0, self_amount);

            let legs = vec![recv_leg, self_leg.clone(), sent_leg.clone(), self_leg];
            let sender_in_leg_indices = BTreeSet::from([1, 2]);
            let receiver_in_leg_indices = BTreeSet::from([0, 3]);
            let pending_sent_amount = sent_amount + self_amount;
            let pending_recv_amount = recv_amount + self_amount;

            let id = PallasFr::rand(&mut rng);
            let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id.clone());
            account.balance = 1000;
            account.counter = legs.len() as PendingTxnCounter;
            let account_comm = account.commit(account_comm_key.clone()).unwrap();

            let proof = PobWithAnyoneProof::new(
                &mut rng,
                sk.0,
                sk_e.0,
                &account,
                account_comm.clone(),
                legs.clone(),
                sender_in_leg_indices.clone(),
                receiver_in_leg_indices.clone(),
                pending_sent_amount,
                pending_recv_amount,
                nonce,
                account_comm_key.clone(),
                enc_gen,
            )
            .unwrap();

            proof
                .verify(
                    asset_id,
                    account.balance,
                    account.counter,
                    id,
                    &pk.0,
                    &pk_e.0,
                    account_comm,
                    legs,
                    sender_in_leg_indices,
                    receiver_in_leg_indices,
                    pending_sent_amount,
                    pending_recv_amount,
                    nonce,
                    account_comm_key.clone(),
                    enc_gen,
                )
                .unwrap();

            // A leg where the account is only the sender cannot be listed in both roles.
            let legs = vec![sent_leg.clone(), sent_leg];
            let sender_in_leg_indices = BTreeSet::from([0]);
            let receiver_in_leg_indices = BTreeSet::from([1]);

            let id = PallasFr::rand(&mut rng);
            let (mut account, _, _, _) = new_account(&mut rng, asset_id, pk, pk_e, id.clone());
            account.balance = 1000;
            account.counter = legs.len() as PendingTxnCounter;
            let account_comm = account.commit(account_comm_key.clone()).unwrap();

            let proof = PobWithAnyoneProof::new(
                &mut rng,
                sk.0,
                sk_e.0,
                &account,
                account_comm.clone(),
                legs.clone(),
                sender_in_leg_indices.clone(),
                receiver_in_leg_indices.clone(),
                sent_amount,
                sent_amount,
                nonce,
                account_comm_key.clone(),
                enc_gen,
            )
            .unwrap();

            assert!(
                proof
                    .verify(
                        asset_id,
                        account.balance,
                        account.counter,
                        id,
                        &pk.0,
                        &pk_e.0,
                        account_comm,
                        legs,
                        sender_in_leg_indices,
                        receiver_in_leg_indices,
                        sent_amount,
                        sent_amount,
                        nonce,
                        account_comm_key.clone(),
                        enc_gen,
                    )
                    .is_err()
            );
        }
    }
}
