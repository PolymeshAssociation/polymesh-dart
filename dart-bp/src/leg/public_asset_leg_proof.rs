use crate::dst;
use crate::error::Result;
use crate::leg::leg_proof::{
    ensure_eph_key_not_identity, ensure_participant_prime_cts_not_identity,
};
use crate::leg::{Leg, LegEncryption, LegEncryptionRandomness};
use crate::util::{bp_gens_for_vec_commitment, handle_verification_tuple};
use crate::{Error, LEG_ENC_LABEL, NONCE_LABEL, TXN_CHALLENGE_LABEL, add_to_transcript};
use ark_ec::short_weierstrass::{Affine, SWCurveConfig};
use ark_ff::Field;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::UniformRand;
use ark_std::marker::PhantomData;
use ark_std::string::ToString;
use ark_std::{format, vec, vec::Vec};
use bulletproofs::r1cs::{
    ConstraintSystem, LinearCombination, Prover, R1CSProof, Variable, VerificationTuple, Verifier,
};
use bulletproofs::{BulletproofGens, PedersenGens};
use curve_tree_relations::range_proof::range_proof;
use dock_crypto_utils::randomized_mult_checker::RandomizedMultChecker;
use dock_crypto_utils::transcript::MerlinTranscript;
use dock_crypto_utils::transcript::Transcript;
use polymesh_dart_common::AssetId;
use polymesh_dart_common::{BALANCE_BITS, Balance};
use rand_core::CryptoRngCore;
use schnorr_pok::discrete_log::{PokDiscreteLogProtocol, PokPedersenCommitmentProtocol};
use schnorr_pok::partial::{PartialPokDiscreteLog, PartialPokPedersenCommitment};
use schnorr_pok::{SchnorrChallengeContributor, SchnorrCommitment, SchnorrResponse};
use zeroize::Zeroize;

pub const PUBLIC_ASSET_LEG_PROOF_TXN_LABEL: &[u8; 31] = b"public-asset-leg-creation-proof";

/// This leg creation proof is used when asset-id is revealed to the verifier so there is no curve
/// tree proof and the auditor and mediator public keys are also known to the verifier
#[derive(Clone, Debug, CanonicalSerialize, CanonicalDeserialize)]
pub struct PublicAssetLegCreationProof<G: SWCurveConfig> {
    /// When this is None, external [`R1CSProof`] will be used and [`PublicAssetLegCreationProof`] only
    /// contains proof for the sigma protocols and enforces the Bulletproof constraints.
    pub r1cs_proof: Option<R1CSProof<Affine<G>>>,
    /// Commitment to randomness and response for proving knowledge of amount in twisted Elgamal encryption of amount.
    /// Using Schnorr protocol (step 1 and 3 of Schnorr).
    pub resp_amount_enc: PartialPokPedersenCommitment<Affine<G>>,
    pub resp_ct_s: PartialPokPedersenCommitment<Affine<G>>,
    /// Response for proving `ct_s' = enc_key_gen * r_5`
    pub resp_ct_s_prime: PartialPokDiscreteLog<Affine<G>>,
    /// Response for proving `S[0]' = S[0] * r_5/r_1`
    pub resp_eph_pk_s_prime: PartialPokDiscreteLog<Affine<G>>,
    pub resp_ct_r: PartialPokPedersenCommitment<Affine<G>>,
    /// Response for proving `ct_r' = enc_key_gen * r_6`
    pub resp_ct_r_prime: PartialPokDiscreteLog<Affine<G>>,
    /// Response for proving `R[1]' = R[1] * r_6/r_2`
    pub resp_eph_pk_r_prime: PartialPokDiscreteLog<Affine<G>>,
    pub resp_eph_pk_s_v: PartialPokDiscreteLog<Affine<G>>,
    pub resp_eph_pk_r_v: PartialPokDiscreteLog<Affine<G>>,
    pub resp_eph_pk_s_r: Option<PartialPokDiscreteLog<Affine<G>>>,
    pub resp_eph_pk_r_s: Option<PartialPokDiscreteLog<Affine<G>>>,
    /// Proof of correctness of ephemeral public keys of asset auditors.
    pub resp_eph_pk_enc: Vec<(
        PartialPokDiscreteLog<Affine<G>>,
        PartialPokDiscreteLog<Affine<G>>,
        PartialPokDiscreteLog<Affine<G>>,
    )>,
    /// Proof of correctness of ephemeral public keys of public auditors.
    pub resp_eph_pk_public_enc: Vec<(
        PartialPokDiscreteLog<Affine<G>>,
        PartialPokDiscreteLog<Affine<G>>,
        PartialPokDiscreteLog<Affine<G>>,
    )>,
    /// Bulletproof vector commitment to `[amount, r_1, r_2, r_3, 1/r_1, 1/r_2, r_3/r_1, r_3/r_2, r_5, r_5/r_1, r_6, r_6/r_2]`.
    /// And this list might additionally have `r_2/r_1, r_1/r_2` as well if senders and receivers are allowed
    /// to see each other
    pub comm_r_i_amount: Affine<G>,
    /// Carries the commitment to randomness `t` from step 1.
    pub resp_comm_r_i_amount: SchnorrResponse<Affine<G>>,
}

#[cfg_attr(
    all(test, feature = "nightly_mocking_tests"),
    mocktopus::macros::mockable
)]
impl<G: SWCurveConfig> PublicAssetLegCreationProof<G> {
    pub fn new<R: CryptoRngCore>(
        rng: &mut R,
        leg: Leg<Affine<G>>,
        leg_enc: LegEncryption<Affine<G>>,
        leg_enc_rand: LegEncryptionRandomness<G::ScalarField>,
        nonce: &[u8],
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
    ) -> Result<Self> {
        let transcript = MerlinTranscript::new(PUBLIC_ASSET_LEG_PROOF_TXN_LABEL);
        let mut prover = Prover::new(&leaf_level_pc_gens, transcript);

        let mut proof = Self::new_with_given_prover(
            rng,
            leg,
            leg_enc,
            leg_enc_rand,
            nonce,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            enc_key_gen,
            enc_gen,
            &mut prover,
        )?;

        let r1cs_proof = prover.prove_with_rng(leaf_level_bp_gens, rng)?;
        proof.r1cs_proof = Some(r1cs_proof);

        Ok(proof)
    }

    pub fn new_with_given_prover<R: CryptoRngCore>(
        rng: &mut R,
        leg: Leg<Affine<G>>,
        leg_enc: LegEncryption<Affine<G>>,
        leg_enc_rand: LegEncryptionRandomness<G::ScalarField>,
        nonce: &[u8],
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
        prover: &mut Prover<MerlinTranscript, Affine<G>>,
    ) -> Result<Self> {
        {
            let transcript_ref = prover.transcript();
            add_to_transcript!(transcript_ref, NONCE_LABEL, nonce, LEG_ENC_LABEL, leg_enc,);
        }

        Self::new_with_given_prover_inner(
            rng,
            leg,
            leg_enc,
            leg_enc_rand,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            enc_key_gen,
            enc_gen,
            prover,
        )
    }

    pub(crate) fn new_with_given_prover_inner<R: CryptoRngCore>(
        rng: &mut R,
        leg: Leg<Affine<G>>,
        leg_enc: LegEncryption<Affine<G>>,
        leg_enc_rand: LegEncryptionRandomness<G::ScalarField>,
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
        prover: &mut Prover<MerlinTranscript, Affine<G>>,
    ) -> Result<Self> {
        #[cfg(not(feature = "ignore_prover_input_sanitation"))]
        {
            if !leg_enc.is_asset_id_revealed() {
                return Err(Error::ProofGenerationError(
                    "asset-id is hidden in leg encryption".to_string(),
                ));
            }
        }

        ensure_public_leg_encryption_consistent(&leg, &leg_enc)?;

        let mut r_1 = leg_enc_rand.r1;
        let mut r_2 = leg_enc_rand.r2;
        let mut r_3 = leg_enc_rand.r3;
        let mut r_5 = leg_enc_rand.r5;
        let mut r_6 = leg_enc_rand.r6;

        let visibility = leg_enc.party_visibility();
        let sender_sees_receiver = visibility.sender_sees_receiver();
        let receiver_sees_sender = visibility.receiver_sees_sender();

        let mut r_1_inv = r_1.inverse().ok_or_else(|| Error::InvertingZero)?;
        let mut r_2_inv = r_2.inverse().ok_or_else(|| Error::InvertingZero)?;
        let mut r_3_r_1_inv = r_3 * r_1_inv;
        let mut r_3_r_2_inv = r_3 * r_2_inv;
        let mut r_5_r_1_inv = r_5 * r_1_inv;
        let mut r_6_r_2_inv = r_6 * r_2_inv;
        let r_2_r_1_inv = sender_sees_receiver.then(|| r_2 * r_1_inv);
        let r_1_r_2_inv = receiver_sees_sender.then(|| r_1 * r_2_inv);

        let mut amount_blinding = G::ScalarField::rand(rng);
        let mut r_1_blinding = G::ScalarField::rand(rng);
        let mut r_2_blinding = G::ScalarField::rand(rng);
        let mut r_3_blinding = G::ScalarField::rand(rng);
        let mut r_1_inv_blinding = G::ScalarField::rand(rng);
        let mut r_2_inv_blinding = G::ScalarField::rand(rng);
        let mut r_3_r_1_inv_blinding = G::ScalarField::rand(rng);
        let mut r_3_r_2_inv_blinding = G::ScalarField::rand(rng);
        let mut r_5_blinding = G::ScalarField::rand(rng);
        let mut r_5_r_1_inv_blinding = G::ScalarField::rand(rng);
        let mut r_6_blinding = G::ScalarField::rand(rng);
        let mut r_6_r_2_inv_blinding = G::ScalarField::rand(rng);
        let mut r_2_r_1_inv_blinding = sender_sees_receiver.then(|| G::ScalarField::rand(rng));
        let mut r_1_r_2_inv_blinding = receiver_sees_sender.then(|| G::ScalarField::rand(rng));

        let mut amount = G::ScalarField::from(leg.core.amount);

        // In the following comments, S and R are the ephemeral public keys of sender and receiver respectively
        // A and M refer to ephemeral public keys of auditor and mediator and depending on the context, they may
        // refer to asset's or the extra (always public) ones specified by the leg creator

        // For proving ct_s = enc_key_gen * r_1 + S[0] * r_1^{-1}
        let ct_s_proto = PokPedersenCommitmentProtocol::init(
            r_1,
            r_1_blinding,
            &enc_key_gen,
            r_1_inv,
            r_1_inv_blinding,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
        );

        // For proving ct_s' = enc_key_gen * r_5
        let ct_s_prime_proto = PokDiscreteLogProtocol::init(r_5, r_5_blinding, &enc_key_gen);

        // For proving ct_r = enc_key_gen * r_2 + R[1] * r_2^{-1}
        let ct_r_proto = PokPedersenCommitmentProtocol::init(
            r_2,
            r_2_blinding,
            &enc_key_gen,
            r_2_inv,
            r_2_inv_blinding,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
        );

        // For proving ct_r' = enc_key_gen * r_6
        let ct_r_prime_proto = PokDiscreteLogProtocol::init(r_6, r_6_blinding, &enc_key_gen);

        // For proving ct_amount = enc_key_gen * r_3 + enc_gen * amount
        let ct_amount_proto = Self::amount_ciphertext_proto(
            r_3,
            r_3_blinding,
            amount,
            amount_blinding,
            enc_key_gen,
            enc_gen,
        );

        // For proving S[2] = S[0] * r_3/r_1
        let eph_pk_s_v_proto = PokDiscreteLogProtocol::init(
            r_3_r_1_inv,
            r_3_r_1_inv_blinding,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
        );

        // For proving S[0]' = S[0] * r_5/r_1 — the same sender point behind the second encryption.
        let eph_pk_s_prime_proto = PokDiscreteLogProtocol::init(
            r_5_r_1_inv,
            r_5_r_1_inv_blinding,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
        );

        // For proving R[2] = R[1] * r_3/r_2
        let eph_pk_r_v_proto = PokDiscreteLogProtocol::init(
            r_3_r_2_inv,
            r_3_r_2_inv_blinding,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
        );

        // For proving R[1]' = R[1] * r_6/r_2 — the same receiver point behind the second encryption.
        let eph_pk_r_prime_proto = PokDiscreteLogProtocol::init(
            r_6_r_2_inv,
            r_6_r_2_inv_blinding,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
        );

        // S[1] (eph_pk_s.r2) is present iff the sender can see the receiver. Prove S[1] = S[0] * r_2/r_1.
        let eph_pk_s_r_proto = sender_sees_receiver.then(|| {
            PokDiscreteLogProtocol::init(
                r_2_r_1_inv.unwrap(),
                r_2_r_1_inv_blinding.unwrap(),
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
            )
        });
        // R[0] (eph_pk_r.r1) is present iff the receiver can see the sender. Prove R[0] = R[1] * r_1/r_2.
        let eph_pk_r_s_proto = receiver_sees_sender.then(|| {
            PokDiscreteLogProtocol::init(
                r_1_r_2_inv.unwrap(),
                r_1_r_2_inv_blinding.unwrap(),
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
            )
        });

        let mut eph_pk_enc_proto = Vec::with_capacity(leg_enc.eph_pk_enc_keys.len());
        let mut eph_pk_public_enc_proto = Vec::with_capacity(leg_enc.eph_pk_public_enc_keys.len());

        for enc_key in &leg.enc_keys {
            // For proving
            // - A[i][0] = pk_en[i] * r_1
            // - A[i][1] = pk_en[i] * r_2
            // - A[i][2] = pk_en[i] * r_3
            eph_pk_enc_proto.push((
                PokDiscreteLogProtocol::init(r_1, r_1_blinding, enc_key),
                PokDiscreteLogProtocol::init(r_2, r_2_blinding, enc_key),
                PokDiscreteLogProtocol::init(r_3, r_3_blinding, enc_key),
            ));
        }

        for pk in &leg.public_enc_keys {
            // For proving
            // - A[i][0] = pk_en[i] * r_1
            // - A[i][1] = pk_en[i] * r_2
            // - A[i][2] = pk_en[i] * r_3
            eph_pk_public_enc_proto.push((
                PokDiscreteLogProtocol::init(r_1, r_1_blinding, pk),
                PokDiscreteLogProtocol::init(r_2, r_2_blinding, pk),
                PokDiscreteLogProtocol::init(r_3, r_3_blinding, pk),
            ));
        }

        let mut comm_r_i_blinding = G::ScalarField::rand(rng);
        let mut t_comm_r_i_amount_blinding = G::ScalarField::rand(rng);
        let (comm_r_i_amount, t_comm_r_i_amount) = Self::amount_and_randomness_commitment(
            amount,
            leg.core.amount,
            amount_blinding,
            r_1,
            r_2,
            r_3,
            r_1_inv,
            r_2_inv,
            r_3_r_1_inv,
            r_3_r_2_inv,
            r_5,
            r_5_r_1_inv,
            r_6,
            r_6_r_2_inv,
            r_2_r_1_inv,
            r_1_r_2_inv,
            r_1_blinding,
            r_2_blinding,
            r_3_blinding,
            r_1_inv_blinding,
            r_2_inv_blinding,
            r_3_r_1_inv_blinding,
            r_3_r_2_inv_blinding,
            r_5_blinding,
            r_5_r_1_inv_blinding,
            r_6_blinding,
            r_6_r_2_inv_blinding,
            r_2_r_1_inv_blinding,
            r_1_r_2_inv_blinding,
            comm_r_i_blinding,
            t_comm_r_i_amount_blinding,
            sender_sees_receiver,
            receiver_sees_sender,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            prover,
        )?;

        let mut wits = vec![
            amount,
            r_1,
            r_2,
            r_3,
            r_1_inv,
            r_2_inv,
            r_3_r_1_inv,
            r_3_r_2_inv,
            r_5,
            r_5_r_1_inv,
            r_6,
            r_6_r_2_inv,
        ];
        if sender_sees_receiver {
            wits.push(r_2_r_1_inv.unwrap());
        }
        if receiver_sees_sender {
            wits.push(r_1_r_2_inv.unwrap());
        }

        Zeroize::zeroize(&mut amount);
        Zeroize::zeroize(&mut r_1);
        Zeroize::zeroize(&mut r_2);
        Zeroize::zeroize(&mut r_3);
        Zeroize::zeroize(&mut r_5);
        Zeroize::zeroize(&mut r_6);
        Zeroize::zeroize(&mut r_1_inv);
        Zeroize::zeroize(&mut r_2_inv);
        Zeroize::zeroize(&mut r_3_r_1_inv);
        Zeroize::zeroize(&mut r_3_r_2_inv);
        Zeroize::zeroize(&mut r_5_r_1_inv);
        Zeroize::zeroize(&mut r_6_r_2_inv);
        Zeroize::zeroize(&mut amount_blinding);
        Zeroize::zeroize(&mut r_1_blinding);
        Zeroize::zeroize(&mut r_2_blinding);
        Zeroize::zeroize(&mut r_3_blinding);
        Zeroize::zeroize(&mut r_1_inv_blinding);
        Zeroize::zeroize(&mut r_2_inv_blinding);
        Zeroize::zeroize(&mut r_3_r_1_inv_blinding);
        Zeroize::zeroize(&mut r_3_r_2_inv_blinding);
        Zeroize::zeroize(&mut r_5_blinding);
        Zeroize::zeroize(&mut r_5_r_1_inv_blinding);
        Zeroize::zeroize(&mut r_6_blinding);
        Zeroize::zeroize(&mut r_6_r_2_inv_blinding);
        Zeroize::zeroize(&mut t_comm_r_i_amount_blinding);
        Zeroize::zeroize(&mut r_2_r_1_inv_blinding);
        Zeroize::zeroize(&mut r_1_r_2_inv_blinding);

        {
            let mut transcript_ref = prover.transcript();

            ct_s_proto.challenge_contribution(
                &enc_key_gen,
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
                &leg_enc.ct_s(),
                dst::PUBLIC_ASSET_LEG_CREATE_CT_S,
                &mut transcript_ref,
            )?;

            ct_s_prime_proto.challenge_contribution(
                &enc_key_gen,
                &leg_enc.ct_s_prime(),
                dst::PUBLIC_ASSET_LEG_CREATE_CT_S_PRIME,
                &mut transcript_ref,
            )?;

            ct_r_proto.challenge_contribution(
                &enc_key_gen,
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
                &leg_enc.ct_r(),
                dst::PUBLIC_ASSET_LEG_CREATE_CT_R,
                &mut transcript_ref,
            )?;

            ct_r_prime_proto.challenge_contribution(
                &enc_key_gen,
                &leg_enc.ct_r_prime(),
                dst::PUBLIC_ASSET_LEG_CREATE_CT_R_PRIME,
                &mut transcript_ref,
            )?;

            ct_amount_proto.challenge_contribution(
                &enc_key_gen,
                &enc_gen,
                &leg_enc.ct_amount(),
                dst::PUBLIC_ASSET_LEG_CREATE_CT_AMOUNT,
                &mut transcript_ref,
            )?;

            eph_pk_s_v_proto.challenge_contribution(
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r3,
                dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_S_V,
                &mut transcript_ref,
            )?;

            eph_pk_s_prime_proto.challenge_contribution(
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r5,
                dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_S_PRIME,
                &mut transcript_ref,
            )?;

            eph_pk_r_v_proto.challenge_contribution(
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r3,
                dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_R_V,
                &mut transcript_ref,
            )?;

            eph_pk_r_prime_proto.challenge_contribution(
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r6,
                dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_R_PRIME,
                &mut transcript_ref,
            )?;

            if let Some(p) = &eph_pk_s_r_proto {
                p.challenge_contribution(
                    &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
                    &leg_enc
                        .leg_enc_core_and_eph_keys
                        .eph_pk_s
                        .r2
                        .ok_or_else(|| {
                            Error::IncompatibleLegAndLegEncryption(
                                "Missing sender-to-receiver ephemeral key".into(),
                            )
                        })?,
                    dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_S_R,
                    &mut transcript_ref,
                )?;
            }

            if let Some(p) = &eph_pk_r_s_proto {
                p.challenge_contribution(
                    &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
                    &leg_enc
                        .leg_enc_core_and_eph_keys
                        .eph_pk_r
                        .r1
                        .ok_or_else(|| {
                            Error::IncompatibleLegAndLegEncryption(
                                "Missing receiver-to-sender ephemeral key".into(),
                            )
                        })?,
                    dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_R_S,
                    &mut transcript_ref,
                )?;
            }

            for ((p, enc_key), eph_pk_enc_key) in eph_pk_enc_proto
                .iter_mut()
                .zip(leg.enc_keys.iter())
                .zip(leg_enc.eph_pk_enc_keys.iter())
            {
                p.0.challenge_contribution(
                    enc_key,
                    &eph_pk_enc_key.r1,
                    dst::PUBLIC_ASSET_LEG_CREATE_ENC_KEY_R1,
                    &mut transcript_ref,
                )?;
                p.1.challenge_contribution(
                    enc_key,
                    &eph_pk_enc_key.r2,
                    dst::PUBLIC_ASSET_LEG_CREATE_ENC_KEY_R2,
                    &mut transcript_ref,
                )?;
                p.2.challenge_contribution(
                    enc_key,
                    &eph_pk_enc_key.r3,
                    dst::PUBLIC_ASSET_LEG_CREATE_ENC_KEY_R3,
                    &mut transcript_ref,
                )?;
            }

            for ((p, pk), eph_pk_public_enc_key) in eph_pk_public_enc_proto
                .iter_mut()
                .zip(leg.public_enc_keys.iter())
                .zip(leg_enc.eph_pk_public_enc_keys.iter())
            {
                p.0.challenge_contribution(
                    pk,
                    &eph_pk_public_enc_key.r1,
                    dst::PUBLIC_ASSET_LEG_CREATE_PUBLIC_ENC_R1,
                    &mut transcript_ref,
                )?;
                p.1.challenge_contribution(
                    pk,
                    &eph_pk_public_enc_key.r2,
                    dst::PUBLIC_ASSET_LEG_CREATE_PUBLIC_ENC_R2,
                    &mut transcript_ref,
                )?;
                p.2.challenge_contribution(
                    pk,
                    &eph_pk_public_enc_key.r3,
                    dst::PUBLIC_ASSET_LEG_CREATE_PUBLIC_ENC_R3,
                    &mut transcript_ref,
                )?;
            }

            t_comm_r_i_amount.challenge_contribution(
                dst::PUBLIC_ASSET_LEG_CREATE_BP_R_I_AMOUNT,
                &mut transcript_ref,
            )?;
        }

        let challenge = prover
            .transcript()
            .challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        // Responses for various r_i and its variations and amount are present in response for t_comm_r_i_amount
        let resp_ct_s = ct_s_proto.gen_partial_proof();
        let resp_ct_s_prime = ct_s_prime_proto.gen_partial_proof();
        let resp_eph_pk_s_prime = eph_pk_s_prime_proto.gen_partial_proof();
        let resp_ct_r = ct_r_proto.gen_partial_proof();
        let resp_ct_r_prime = ct_r_prime_proto.gen_partial_proof();
        let resp_eph_pk_r_prime = eph_pk_r_prime_proto.gen_partial_proof();
        let resp_ct_amount = ct_amount_proto.gen_partial_proof();
        let resp_eph_pk_s_v = eph_pk_s_v_proto.gen_partial_proof();
        let resp_eph_pk_r_v = eph_pk_r_v_proto.gen_partial_proof();

        let resp_eph_pk_s_r = eph_pk_s_r_proto.map(|p| p.gen_partial_proof());
        let resp_eph_pk_r_s = eph_pk_r_s_proto.map(|p| p.gen_partial_proof());

        let resp_eph_pk_enc = eph_pk_enc_proto
            .into_iter()
            .map(|(p0, p1, p2)| {
                (
                    p0.gen_partial_proof(),
                    p1.gen_partial_proof(),
                    p2.gen_partial_proof(),
                )
            })
            .collect();
        let resp_eph_pk_public_enc = eph_pk_public_enc_proto
            .into_iter()
            .map(|(p0, p1, p2)| {
                (
                    p0.gen_partial_proof(),
                    p1.gen_partial_proof(),
                    p2.gen_partial_proof(),
                )
            })
            .collect();

        // For this commitment, the witness will extra blinding from BP
        wits.insert(0, comm_r_i_blinding);
        let resp_comm_r_i_amount = t_comm_r_i_amount.response(&wits, &challenge)?;

        Zeroize::zeroize(&mut comm_r_i_blinding);
        Zeroize::zeroize(&mut wits);
        Ok(Self {
            r1cs_proof: None,
            resp_amount_enc: resp_ct_amount,
            resp_ct_s,
            resp_ct_s_prime,
            resp_eph_pk_s_prime,
            resp_ct_r,
            resp_ct_r_prime,
            resp_eph_pk_r_prime,
            resp_eph_pk_s_v,
            resp_eph_pk_r_v,
            resp_eph_pk_s_r,
            resp_eph_pk_r_s,
            resp_eph_pk_enc,
            resp_eph_pk_public_enc,
            comm_r_i_amount,
            resp_comm_r_i_amount,
        })
    }

    /// Verifier will know the asset-id and thus know the encryption (auditor) keys.
    /// `enc_keys` are the encryption (auditor) keys associated with the asset
    /// and become known to the verifier since the asset-id is known.
    /// `public_enc_keys` are the extra encryption (auditor) specified by leg creator and
    /// are always known to the verifier
    /// `asset_id` is the public asset-id (must match the revealed asset-id in `leg_enc`).
    pub fn verify<R: CryptoRngCore>(
        &self,
        rng: &mut R,
        leg_enc: LegEncryption<Affine<G>>,
        asset_id: AssetId,
        enc_keys: Vec<Affine<G>>,
        public_enc_keys: Vec<Affine<G>>,
        nonce: &[u8],
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
    ) -> Result<()> {
        let tuple = self.verify_and_return_tuples(
            leg_enc,
            asset_id,
            enc_keys,
            public_enc_keys,
            nonce,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            enc_key_gen,
            enc_gen,
            rng,
            rmc.as_deref_mut(),
        )?;

        handle_verification_tuple(tuple, leaf_level_pc_gens, leaf_level_bp_gens, rmc)
    }

    /// `enc_keys` are the encryption (auditor) keys associated with the asset
    /// and become known to the verifier since the asset-id is known.
    /// `public_enc_keys` are the extra encryption (auditor) specified by leg creator and are always
    ///  known to the verifier.
    /// `asset_id` is the public asset-id (must match the revealed asset-id in `leg_enc`).
    pub fn verify_and_return_tuples<R: CryptoRngCore>(
        &self,
        leg_enc: LegEncryption<Affine<G>>,
        asset_id: AssetId,
        enc_keys: Vec<Affine<G>>,
        public_enc_keys: Vec<Affine<G>>,
        nonce: &[u8],
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
        rng: &mut R,
        rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
    ) -> Result<VerificationTuple<Affine<G>>> {
        let verifier_transcript = MerlinTranscript::new(PUBLIC_ASSET_LEG_PROOF_TXN_LABEL);
        let mut verifier = Verifier::new(verifier_transcript);
        self.verify_sigma_protocols_and_enforce_constraints(
            leg_enc,
            asset_id,
            enc_keys,
            public_enc_keys,
            nonce,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            enc_key_gen,
            enc_gen,
            &mut verifier,
            rmc,
        )?;

        let proof = self
            .r1cs_proof
            .as_ref()
            .ok_or_else(|| Error::ProofVerificationError("R1CS proof is missing".to_string()))?;
        let tuple = verifier.verification_scalars_and_points_with_rng(proof, rng)?;
        Ok(tuple)
    }

    /// `enc_keys` are the encryption (auditor) keys associated with the asset
    /// and become known to the verifier since the asset-id is known.
    /// `public_enc_keys` are the extra encryption (auditor) specified by leg creator and are always
    ///  known to the verifier.
    /// `asset_id` is the public asset-id (must match the revealed asset-id in `leg_enc`).
    pub fn verify_sigma_protocols_and_enforce_constraints(
        &self,
        leg_enc: LegEncryption<Affine<G>>,
        asset_id: AssetId,
        enc_keys: Vec<Affine<G>>,
        public_enc_keys: Vec<Affine<G>>,
        nonce: &[u8],
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
        verifier: &mut Verifier<MerlinTranscript, Affine<G>>,
        rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
    ) -> Result<()> {
        {
            add_to_transcript!(
                verifier.transcript(),
                NONCE_LABEL,
                nonce,
                LEG_ENC_LABEL,
                leg_enc,
            );
        }

        self.verify_sigma_protocols_and_enforce_constraints_inner(
            leg_enc,
            asset_id,
            enc_keys,
            public_enc_keys,
            leaf_level_pc_gens,
            leaf_level_bp_gens,
            enc_key_gen,
            enc_gen,
            verifier,
            rmc,
        )
    }

    pub(crate) fn verify_sigma_protocols_and_enforce_constraints_inner(
        &self,
        leg_enc: LegEncryption<Affine<G>>,
        asset_id: AssetId,
        enc_keys: Vec<Affine<G>>,
        public_enc_keys: Vec<Affine<G>>,
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
        verifier: &mut Verifier<MerlinTranscript, Affine<G>>,
        mut rmc: Option<&mut RandomizedMultChecker<Affine<G>>>,
    ) -> Result<()> {
        if !leg_enc.is_asset_id_revealed() {
            return Err(Error::ProofVerificationError(
                "asset-id is hidden in leg encryption".to_string(),
            ));
        }
        if leg_enc.asset_id().unwrap() != asset_id {
            return Err(Error::ProofVerificationError(format!(
                "asset_id mismatch: leg_enc has {:?} but verify was called with {}",
                leg_enc.asset_id(),
                asset_id
            )));
        }

        if self.resp_eph_pk_enc.len() != enc_keys.len() {
            return Err(Error::ProofVerificationError(format!(
                "resp_eph_pk_enc.len() != enc_keys.len() ({} != {})",
                self.resp_eph_pk_enc.len(),
                enc_keys.len()
            )));
        }
        if self.resp_eph_pk_public_enc.len() != public_enc_keys.len() {
            return Err(Error::ProofVerificationError(format!(
                "resp_eph_pk_public_enc.len() != public_enc_keys.len() ({} != {})",
                self.resp_eph_pk_public_enc.len(),
                public_enc_keys.len()
            )));
        }

        // Mediator entries are not created when asset-id is revealed.
        if leg_enc.mediators.is_some() {
            return Err(Error::ProofVerificationError(
                "mediators must be absent when asset-id is revealed".to_string(),
            ));
        }

        if leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r4.is_some()
            || leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r4.is_some()
            || leg_enc.eph_pk_enc_keys.iter().any(|e| e.r4.is_some())
            || leg_enc
                .eph_pk_public_enc_keys
                .iter()
                .any(|e| e.r4.is_some())
        {
            return Err(Error::ProofVerificationError(
                "asset-id (r4) ephemeral keys must be absent when asset-id is revealed".to_string(),
            ));
        }

        if leg_enc.eph_pk_enc_keys.len() != enc_keys.len() {
            return Err(Error::ProofVerificationError(format!(
                "leg_enc.eph_pk_enc_keys.len() != enc_keys.len() ({} != {})",
                leg_enc.eph_pk_enc_keys.len(),
                enc_keys.len()
            )));
        }
        if leg_enc.eph_pk_public_enc_keys.len() != public_enc_keys.len() {
            return Err(Error::ProofVerificationError(format!(
                "leg_enc.eph_pk_public_enc_keys.len() != public_enc_keys.len() ({} != {})",
                leg_enc.eph_pk_public_enc_keys.len(),
                public_enc_keys.len()
            )));
        }

        let visibility = leg_enc.party_visibility();
        let sender_sees_receiver = visibility.sender_sees_receiver();
        let receiver_sees_sender = visibility.receiver_sees_sender();

        if self.resp_eph_pk_s_r.is_some() != sender_sees_receiver {
            return Err(Error::ProofVerificationError(
                "resp_eph_pk_s_r presence must match sender-sees-receiver visibility".to_string(),
            ));
        }
        if self.resp_eph_pk_r_s.is_some() != receiver_sees_sender {
            return Err(Error::ProofVerificationError(
                "resp_eph_pk_r_s presence must match receiver-sees-sender visibility".to_string(),
            ));
        }

        let num_vis_resps = sender_sees_receiver as usize + receiver_sees_sender as usize;
        let required_resp_comm_len = 13 + num_vis_resps;
        if self.resp_comm_r_i_amount.0.len() != required_resp_comm_len {
            return Err(Error::ProofVerificationError(format!(
                "resp_comm_r_i_amount response length is {} but expected {}",
                self.resp_comm_r_i_amount.0.len(),
                required_resp_comm_len
            )));
        }

        ensure_eph_key_not_identity(&leg_enc, Error::ProofVerificationError)?;

        ensure_participant_prime_cts_not_identity(&leg_enc, Error::ProofVerificationError)?;

        let vars = verifier.commit_vec(12 + num_vis_resps, self.comm_r_i_amount);
        Self::enforce_constraints(
            &mut *verifier,
            None,
            vars,
            sender_sees_receiver,
            receiver_sees_sender,
        )?;

        let mut transcript_ref = verifier.transcript();

        self.resp_ct_s.challenge_contribution(
            &enc_key_gen,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
            &leg_enc.ct_s(),
            dst::PUBLIC_ASSET_LEG_CREATE_CT_S,
            &mut transcript_ref,
        )?;

        self.resp_ct_s_prime.challenge_contribution(
            &enc_key_gen,
            &leg_enc.ct_s_prime(),
            dst::PUBLIC_ASSET_LEG_CREATE_CT_S_PRIME,
            &mut transcript_ref,
        )?;

        self.resp_ct_r.challenge_contribution(
            &enc_key_gen,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
            &leg_enc.ct_r(),
            dst::PUBLIC_ASSET_LEG_CREATE_CT_R,
            &mut transcript_ref,
        )?;

        self.resp_ct_r_prime.challenge_contribution(
            &enc_key_gen,
            &leg_enc.ct_r_prime(),
            dst::PUBLIC_ASSET_LEG_CREATE_CT_R_PRIME,
            &mut transcript_ref,
        )?;

        self.resp_amount_enc.challenge_contribution(
            &enc_key_gen,
            &enc_gen,
            &leg_enc.ct_amount(),
            dst::PUBLIC_ASSET_LEG_CREATE_CT_AMOUNT,
            &mut transcript_ref,
        )?;

        self.resp_eph_pk_s_v.challenge_contribution(
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r3,
            dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_S_V,
            &mut transcript_ref,
        )?;

        self.resp_eph_pk_s_prime.challenge_contribution(
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r5,
            dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_S_PRIME,
            &mut transcript_ref,
        )?;

        self.resp_eph_pk_r_v.challenge_contribution(
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r3,
            dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_R_V,
            &mut transcript_ref,
        )?;

        self.resp_eph_pk_r_prime.challenge_contribution(
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
            &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r6,
            dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_R_PRIME,
            &mut transcript_ref,
        )?;

        if sender_sees_receiver {
            let resp = self.resp_eph_pk_s_r.as_ref().ok_or_else(|| {
                Error::ProofVerificationError(
                    "sender sees receiver but resp_eph_pk_s_r is missing".to_string(),
                )
            })?;
            let eph_pk_s_r = leg_enc
                .leg_enc_core_and_eph_keys
                .eph_pk_s
                .r2
                .ok_or_else(|| {
                    Error::ProofVerificationError(
                        "sender sees receiver but leg_enc.eph_pk_s.1 is missing".to_string(),
                    )
                })?;
            resp.challenge_contribution(
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
                &eph_pk_s_r,
                dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_S_R,
                &mut transcript_ref,
            )?;
        }

        if receiver_sees_sender {
            let resp = self.resp_eph_pk_r_s.as_ref().ok_or_else(|| {
                Error::ProofVerificationError(
                    "receiver sees sender but resp_eph_pk_r_s is missing".to_string(),
                )
            })?;
            let eph_pk_r_s = leg_enc
                .leg_enc_core_and_eph_keys
                .eph_pk_r
                .r1
                .ok_or_else(|| {
                    Error::ProofVerificationError(
                        "receiver sees sender but leg_enc.eph_pk_r.0 is missing".to_string(),
                    )
                })?;
            resp.challenge_contribution(
                &leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
                &eph_pk_r_s,
                dst::PUBLIC_ASSET_LEG_CREATE_EPH_PK_R_S,
                &mut transcript_ref,
            )?;
        }

        // A[i][0] = pk_en[i] * r_1, A[i][1] = pk_en[i] * r_2, A[i][2] = pk_en[i] * r_3
        for ((p, enc_key), eph_pk_enc_key) in self
            .resp_eph_pk_enc
            .iter()
            .zip(enc_keys.iter())
            .zip(leg_enc.eph_pk_enc_keys.iter())
        {
            p.0.challenge_contribution(
                enc_key,
                &eph_pk_enc_key.r1,
                dst::PUBLIC_ASSET_LEG_CREATE_ENC_KEY_R1,
                &mut transcript_ref,
            )?;
            p.1.challenge_contribution(
                enc_key,
                &eph_pk_enc_key.r2,
                dst::PUBLIC_ASSET_LEG_CREATE_ENC_KEY_R2,
                &mut transcript_ref,
            )?;
            p.2.challenge_contribution(
                enc_key,
                &eph_pk_enc_key.r3,
                dst::PUBLIC_ASSET_LEG_CREATE_ENC_KEY_R3,
                &mut transcript_ref,
            )?;
        }

        // A[i][0] = pk_en[i] * r_1, A[i][1] = pk_en[i] * r_2, A[i][2] = pk_en[i] * r_3
        for ((p, pk), eph_pk_public_enc_key) in self
            .resp_eph_pk_public_enc
            .iter()
            .zip(public_enc_keys.iter())
            .zip(leg_enc.eph_pk_public_enc_keys.iter())
        {
            p.0.challenge_contribution(
                pk,
                &eph_pk_public_enc_key.r1,
                dst::PUBLIC_ASSET_LEG_CREATE_PUBLIC_ENC_R1,
                &mut transcript_ref,
            )?;
            p.1.challenge_contribution(
                pk,
                &eph_pk_public_enc_key.r2,
                dst::PUBLIC_ASSET_LEG_CREATE_PUBLIC_ENC_R2,
                &mut transcript_ref,
            )?;
            p.2.challenge_contribution(
                pk,
                &eph_pk_public_enc_key.r3,
                dst::PUBLIC_ASSET_LEG_CREATE_PUBLIC_ENC_R3,
                &mut transcript_ref,
            )?;
        }

        self.resp_comm_r_i_amount.challenge_contribution(
            dst::PUBLIC_ASSET_LEG_CREATE_BP_R_I_AMOUNT,
            &mut transcript_ref,
        )?;

        let challenge = transcript_ref.challenge_scalar::<G::ScalarField>(TXN_CHALLENGE_LABEL);

        // Verify ct_s = enc_key_gen * r_1 + S[0] * r_1^{-1}
        verify_or_rmc_3!(
            rmc,
            self.resp_ct_s,
            "resp_ct_s verification failed",
            leg_enc.leg_enc_core_and_eph_keys.core.ct_s,
            enc_key_gen,
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
            &challenge,
            &self.resp_comm_r_i_amount.0[2],
            &self.resp_comm_r_i_amount.0[5],
        );

        // Verify ct_s' = enc_key_gen * r_5
        verify_or_rmc_2!(
            rmc,
            self.resp_ct_s_prime,
            "resp_ct_s_prime verification failed",
            leg_enc.ct_s_prime(),
            enc_key_gen,
            &challenge,
            &self.resp_comm_r_i_amount.0[9],
        );

        // Verify ct_r = enc_key_gen * r_2 + R[1] * r_2^{-1}
        verify_or_rmc_3!(
            rmc,
            self.resp_ct_r,
            "resp_ct_r verification failed",
            leg_enc.leg_enc_core_and_eph_keys.core.ct_r,
            enc_key_gen,
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
            &challenge,
            &self.resp_comm_r_i_amount.0[3],
            &self.resp_comm_r_i_amount.0[6],
        );

        // Verify ct_r' = enc_key_gen * r_6
        verify_or_rmc_2!(
            rmc,
            self.resp_ct_r_prime,
            "resp_ct_r_prime verification failed",
            leg_enc.ct_r_prime(),
            enc_key_gen,
            &challenge,
            &self.resp_comm_r_i_amount.0[11],
        );

        // Verify ct_amount = enc_key_gen * r_3 + enc_gen * amount
        verify_or_rmc_3!(
            rmc,
            self.resp_amount_enc,
            "resp_amount_enc verification failed",
            leg_enc.leg_enc_core_and_eph_keys.core.ct_amount,
            enc_key_gen,
            enc_gen,
            &challenge,
            &self.resp_comm_r_i_amount.0[4],
            &self.resp_comm_r_i_amount.0[1],
        );

        // Verify S[2] = S[0] * r_3/r_1
        verify_or_rmc_2!(
            rmc,
            self.resp_eph_pk_s_v,
            "resp_eph_pk_s_v verification failed",
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r3,
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
            &challenge,
            &self.resp_comm_r_i_amount.0[7],
        );

        // Verify S[0]' = S[0] * r_5/r_1
        verify_or_rmc_2!(
            rmc,
            self.resp_eph_pk_s_prime,
            "resp_eph_pk_s_prime verification failed",
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r5,
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
            &challenge,
            &self.resp_comm_r_i_amount.0[10],
        );

        // Verify R[2] = R[1] * r_3/r_2
        verify_or_rmc_2!(
            rmc,
            self.resp_eph_pk_r_v,
            "resp_eph_pk_r_v verification failed",
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r3,
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
            &challenge,
            &self.resp_comm_r_i_amount.0[8],
        );

        // Verify R[1]' = R[1] * r_6/r_2
        verify_or_rmc_2!(
            rmc,
            self.resp_eph_pk_r_prime,
            "resp_eph_pk_r_prime verification failed",
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r6,
            leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
            &challenge,
            &self.resp_comm_r_i_amount.0[12],
        );

        if sender_sees_receiver {
            let resp = self.resp_eph_pk_s_r.as_ref().ok_or_else(|| {
                Error::ProofVerificationError(
                    "sender sees receiver but resp_eph_pk_s_r is missing".to_string(),
                )
            })?;
            let eph_pk_s_r = leg_enc
                .leg_enc_core_and_eph_keys
                .eph_pk_s
                .r2
                .ok_or_else(|| {
                    Error::ProofVerificationError(
                        "sender sees receiver but leg_enc.eph_pk_s.1 is missing".to_string(),
                    )
                })?;
            verify_or_rmc_2!(
                rmc,
                resp,
                "resp_eph_pk_s_r verification failed",
                eph_pk_s_r,
                leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r1,
                &challenge,
                &self.resp_comm_r_i_amount.0[13],
            );
        }

        if receiver_sees_sender {
            let resp = self.resp_eph_pk_r_s.as_ref().ok_or_else(|| {
                Error::ProofVerificationError(
                    "receiver sees sender but resp_eph_pk_r_s is missing".to_string(),
                )
            })?;
            let eph_pk_r_s = leg_enc
                .leg_enc_core_and_eph_keys
                .eph_pk_r
                .r1
                .ok_or_else(|| {
                    Error::ProofVerificationError(
                        "receiver sees sender but leg_enc.eph_pk_r.0 is missing".to_string(),
                    )
                })?;
            verify_or_rmc_2!(
                rmc,
                resp,
                "resp_eph_pk_r_s verification failed",
                eph_pk_r_s,
                leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r2,
                &challenge,
                &self.resp_comm_r_i_amount.0[13 + sender_sees_receiver as usize],
            );
        }

        // Verify ephemeral keys for encryption keys: A[i][0] = pk_en[i] * r_1, A[i][1] = pk_en[i] * r_2, A[i][2] = pk_en[i] * r_3
        for (i, ((p, enc_key), eph_pk_enc_key)) in self
            .resp_eph_pk_enc
            .iter()
            .zip(enc_keys.iter())
            .zip(leg_enc.eph_pk_enc_keys.iter())
            .enumerate()
        {
            verify_or_rmc_2!(
                rmc,
                p.0,
                format!("resp_eph_pk_enc[{}].0 verification failed", i),
                eph_pk_enc_key.r1,
                *enc_key,
                &challenge,
                &self.resp_comm_r_i_amount.0[2],
            );
            verify_or_rmc_2!(
                rmc,
                p.1,
                format!("resp_eph_pk_enc[{}].1 verification failed", i),
                eph_pk_enc_key.r2,
                *enc_key,
                &challenge,
                &self.resp_comm_r_i_amount.0[3],
            );
            verify_or_rmc_2!(
                rmc,
                p.2,
                format!("resp_eph_pk_enc[{}].2 verification failed", i),
                eph_pk_enc_key.r3,
                *enc_key,
                &challenge,
                &self.resp_comm_r_i_amount.0[4],
            );
        }

        // Verify public ephemeral keys for encryption keys: A[i][0] = pk_en[i] * r_1, A[i][1] = pk_en[i] * r_2, A[i][2] = pk_en[i] * r_3
        for (i, ((p, pk), eph_pk_public_enc_key)) in self
            .resp_eph_pk_public_enc
            .iter()
            .zip(public_enc_keys.iter())
            .zip(leg_enc.eph_pk_public_enc_keys.iter())
            .enumerate()
        {
            verify_or_rmc_2!(
                rmc,
                p.0,
                format!("resp_eph_pk_public_enc[{}].0 verification failed", i),
                eph_pk_public_enc_key.r1,
                *pk,
                &challenge,
                &self.resp_comm_r_i_amount.0[2],
            );
            verify_or_rmc_2!(
                rmc,
                p.1,
                format!("resp_eph_pk_public_enc[{}].1 verification failed", i),
                eph_pk_public_enc_key.r2,
                *pk,
                &challenge,
                &self.resp_comm_r_i_amount.0[3],
            );
            verify_or_rmc_2!(
                rmc,
                p.2,
                format!("resp_eph_pk_public_enc[{}].2 verification failed", i),
                eph_pk_public_enc_key.r3,
                *pk,
                &challenge,
                &self.resp_comm_r_i_amount.0[4],
            );
        }

        // Verify the commitment to r_i and amount
        verify_schnorr_resp_or_rmc!(
            rmc,
            self.resp_comm_r_i_amount,
            Self::bp_gens(
                sender_sees_receiver,
                receiver_sees_sender,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
            ),
            self.comm_r_i_amount,
            &challenge,
        );

        Ok(())
    }

    fn enforce_constraints<CS: ConstraintSystem<G::ScalarField>>(
        cs: &mut CS,
        amount: Option<Balance>,
        mut committed_variables: Vec<Variable<G::ScalarField>>,
        sender_sees_receiver: bool,
        receiver_sees_sender: bool,
    ) -> Result<()> {
        // Unwrap is fine because caller creates the committed_variables list. r_1/r_2 was pushed
        // after r_2/r_1, so it is popped first.
        let var_r1_r2_inv = receiver_sees_sender.then(|| committed_variables.pop().unwrap());
        let var_r2_r1_inv = sender_sees_receiver.then(|| committed_variables.pop().unwrap());

        let var_r6_r2_inv = committed_variables.pop().unwrap();
        let var_r6 = committed_variables.pop().unwrap();
        let var_r5_r1_inv = committed_variables.pop().unwrap();
        let var_r5 = committed_variables.pop().unwrap();
        let var_r3_r2_inv = committed_variables.pop().unwrap();
        let var_r3_r1_inv = committed_variables.pop().unwrap();
        let var_r2_inv = committed_variables.pop().unwrap();
        let var_r1_inv = committed_variables.pop().unwrap();
        let var_r3 = committed_variables.pop().unwrap();
        let var_r2 = committed_variables.pop().unwrap();
        let var_r1 = committed_variables.pop().unwrap();
        let var_amount = committed_variables.pop().unwrap();

        let lc_one = LinearCombination::from(Variable::One(PhantomData));

        // r_1 * 1/r_1 = 1
        let lc_r1 = LinearCombination::from(var_r1);
        let lc_r1_inv = LinearCombination::from(var_r1_inv);
        let (_, _, one) = cs.multiply(lc_r1.clone(), lc_r1_inv.clone());
        cs.constrain(one - lc_one.clone());

        // r_2 * 1/r_2 = 1
        let lc_r2 = LinearCombination::from(var_r2);
        let lc_r2_inv = LinearCombination::from(var_r2_inv);
        let (_, _, one) = cs.multiply(lc_r2.clone(), lc_r2_inv.clone());
        cs.constrain(one - lc_one);

        let lc_r3 = LinearCombination::from(var_r3);

        // r_1 * r_3/r_1 = r_3
        let (_, _, r3) = cs.multiply(lc_r1.clone(), var_r3_r1_inv.into());
        cs.constrain(lc_r3.clone() - r3);

        // r_2 * r_3/r_2 = r_3
        let (_, _, r3) = cs.multiply(lc_r2.clone(), var_r3_r2_inv.into());
        cs.constrain(lc_r3.clone() - r3);

        let lc_r5 = LinearCombination::from(var_r5);

        // r_1 * r_5/r_1 = r_5.
        let (_, _, r5) = cs.multiply(lc_r1.clone(), var_r5_r1_inv.into());
        cs.constrain(lc_r5.clone() - r5);

        let lc_r6 = LinearCombination::from(var_r6);

        // r_2 * r_6/r_2 = r_6.
        let (_, _, r6) = cs.multiply(lc_r2.clone(), var_r6_r2_inv.into());
        cs.constrain(lc_r6 - r6);

        if sender_sees_receiver {
            // r_1 * r_2/r_1 = r_2
            let (_, _, r2) = cs.multiply(lc_r1.clone(), var_r2_r1_inv.unwrap().into());
            cs.constrain(lc_r2.clone() - r2);
        }
        if receiver_sees_sender {
            // r_2 * r_1/r_2 = r_1
            let (_, _, r1) = cs.multiply(lc_r2, var_r1_r2_inv.unwrap().into());
            cs.constrain(lc_r1 - r1);
        }

        // TODO: What if we do range proof outside circuit? Or using another protocol like Bulletproofs++?
        range_proof(
            cs,
            var_amount.into(),
            amount.map(|a| a as u128),
            BALANCE_BITS.into(),
        )?;
        Ok(())
    }

    fn bp_gens(
        sender_sees_receiver: bool,
        receiver_sees_sender: bool,
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
    ) -> Vec<Affine<G>> {
        let num_vis_resps = sender_sees_receiver as u32 + receiver_sees_sender as u32;
        let mut gens = vec![leaf_level_pc_gens.B_blinding];
        for g in bp_gens_for_vec_commitment(12 + num_vis_resps, leaf_level_bp_gens) {
            gens.push(g);
        }
        gens
    }

    fn amount_ciphertext_proto(
        r_3: G::ScalarField,
        r_3_blinding: G::ScalarField,
        amount: G::ScalarField,
        amount_blinding: G::ScalarField,
        enc_key_gen: Affine<G>,
        enc_gen: Affine<G>,
    ) -> PokPedersenCommitmentProtocol<Affine<G>> {
        PokPedersenCommitmentProtocol::init(
            r_3,
            r_3_blinding,
            &enc_key_gen,
            amount,
            amount_blinding,
            &enc_gen,
        )
    }

    fn amount_and_randomness_commitment(
        amount: G::ScalarField,
        amount_as_balance: Balance,
        amount_blinding: G::ScalarField,
        r_1: G::ScalarField,
        r_2: G::ScalarField,
        r_3: G::ScalarField,
        r_1_inv: G::ScalarField,
        r_2_inv: G::ScalarField,
        r_3_r_1_inv: G::ScalarField,
        r_3_r_2_inv: G::ScalarField,
        r_5: G::ScalarField,
        r_5_r_1_inv: G::ScalarField,
        r_6: G::ScalarField,
        r_6_r_2_inv: G::ScalarField,
        r_2_r_1_inv: Option<G::ScalarField>,
        r_1_r_2_inv: Option<G::ScalarField>,
        r_1_blinding: G::ScalarField,
        r_2_blinding: G::ScalarField,
        r_3_blinding: G::ScalarField,
        r_1_inv_blinding: G::ScalarField,
        r_2_inv_blinding: G::ScalarField,
        r_3_r_1_inv_blinding: G::ScalarField,
        r_3_r_2_inv_blinding: G::ScalarField,
        r_5_blinding: G::ScalarField,
        r_5_r_1_inv_blinding: G::ScalarField,
        r_6_blinding: G::ScalarField,
        r_6_r_2_inv_blinding: G::ScalarField,
        r_2_r_1_inv_blinding: Option<G::ScalarField>,
        r_1_r_2_inv_blinding: Option<G::ScalarField>,
        comm_r_i_blinding: G::ScalarField,
        t_comm_r_i_amount_blinding: G::ScalarField,
        sender_sees_receiver: bool,
        receiver_sees_sender: bool,
        leaf_level_pc_gens: &PedersenGens<Affine<G>>,
        leaf_level_bp_gens: &BulletproofGens<Affine<G>>,
        prover: &mut Prover<MerlinTranscript, Affine<G>>,
    ) -> Result<(Affine<G>, SchnorrCommitment<Affine<G>>)> {
        let mut wits = vec![
            amount,
            r_1,
            r_2,
            r_3,
            r_1_inv,
            r_2_inv,
            r_3_r_1_inv,
            r_3_r_2_inv,
            r_5,
            r_5_r_1_inv,
            r_6,
            r_6_r_2_inv,
        ];
        // Knowledge of r_2 / r_1 is proven when the sender can see the receiver, and r_1 / r_2 when the receiver can see the sender
        if sender_sees_receiver {
            wits.push(r_2_r_1_inv.unwrap());
        }
        if receiver_sees_sender {
            wits.push(r_1_r_2_inv.unwrap());
        }

        // Commitment to `[amount, r_1, r_2, r_3, 1/r_1, 1/r_2, r_3/r_1, r_3/r_2, r_5, r_5/r_1, r_6, r_6/r_2]`. And this list might additionally
        // have `r_2/r_1` and/or `r_1/r_2` depending on which party is allowed to see the other
        let (comm_r_i_amount, vars) =
            prover.commit_vec(&wits, comm_r_i_blinding, leaf_level_bp_gens);

        Self::enforce_constraints(
            &mut *prover,
            Some(amount_as_balance),
            vars,
            sender_sees_receiver,
            receiver_sees_sender,
        )?;

        // Sigma protocol for proving knowledge of `comm_r_i_amount`
        let mut blindings = vec![
            t_comm_r_i_amount_blinding,
            amount_blinding,
            r_1_blinding,
            r_2_blinding,
            r_3_blinding,
            r_1_inv_blinding,
            r_2_inv_blinding,
            r_3_r_1_inv_blinding,
            r_3_r_2_inv_blinding,
            r_5_blinding,
            r_5_r_1_inv_blinding,
            r_6_blinding,
            r_6_r_2_inv_blinding,
        ];
        if sender_sees_receiver {
            blindings.push(r_2_r_1_inv_blinding.unwrap());
        }
        if receiver_sees_sender {
            blindings.push(r_1_r_2_inv_blinding.unwrap());
        }
        let t_comm_r_i_amount = SchnorrCommitment::new(
            &Self::bp_gens(
                sender_sees_receiver,
                receiver_sees_sender,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
            ),
            blindings,
        );

        Ok((comm_r_i_amount, t_comm_r_i_amount))
    }
}

/// Same as [`crate::leg::leg_proof::ensure_leg_encryption_consistent`] but for a revealed asset-id
/// where the leg encryption has no mediator entries.
pub(crate) fn ensure_public_leg_encryption_consistent<G0: SWCurveConfig>(
    leg: &Leg<Affine<G0>>,
    leg_enc: &LegEncryption<Affine<G0>>,
) -> Result<()> {
    #[cfg(feature = "ignore_prover_input_sanitation")]
    {
        let _ = (leg, leg_enc);
        return Ok(());
    }

    #[cfg(not(feature = "ignore_prover_input_sanitation"))]
    {
        if leg_enc.eph_pk_enc_keys.len() != leg.enc_keys.len() {
            return Err(Error::ProofGenerationError(format!(
                "Mismatch in eph_pk_enc_keys length: leg_enc has {} but leg has {} enc_keys",
                leg_enc.eph_pk_enc_keys.len(),
                leg.enc_keys.len()
            )));
        }

        if leg_enc.eph_pk_public_enc_keys.len() != leg.public_enc_keys.len() {
            return Err(Error::ProofGenerationError(format!(
                "Mismatch in eph_pk_public_enc_keys length: leg_enc has {} but leg has {} public_enc_keys",
                leg_enc.eph_pk_public_enc_keys.len(),
                leg.public_enc_keys.len()
            )));
        }

        // Mediator entries are not created when asset-id is revealed.
        if leg_enc.mediators.is_some() {
            return Err(Error::ProofGenerationError(
                "mediators must be absent when asset-id is revealed".to_string(),
            ));
        }

        ensure_eph_key_not_identity(leg_enc, Error::ProofGenerationError)?;
        ensure_participant_prime_cts_not_identity(leg_enc, Error::ProofGenerationError)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    #![allow(deprecated)]

    use super::*;
    use crate::keys::{keygen_enc, keygen_sig};
    use crate::leg::{Leg, LegEncConfig, PartyVisibility};
    use ark_pallas::PallasConfig;
    use ark_serialize::CanonicalSerialize;
    use bulletproofs::hash_to_curve_pasta::hash_to_pallas;
    use bulletproofs::r1cs::{add_verification_tuple_to_rmc, verify_given_verification_tuple};
    use std::time::Instant;

    type Fr = ark_pallas::Fr;

    #[test]
    fn public_asset_leg_proof() {
        let mut rng = rand::thread_rng();

        const NUM_GENS: usize = 1 << 13;

        let label = b"test";
        let sig_key_gen = hash_to_pallas(label, b"sig-key-g").into();
        let enc_key_gen = hash_to_pallas(label, b"enc-key-g").into();
        let enc_gen = hash_to_pallas(label, b"enc-key-h").into();

        let leaf_level_pc_gens = PedersenGens::<Affine<PallasConfig>>::default();
        let leaf_level_bp_gens = BulletproofGens::<Affine<PallasConfig>>::new(NUM_GENS as u32, 1);

        let (_, pk_s_e) = keygen_enc(&mut rng, enc_key_gen);
        let (_, pk_r_e) = keygen_enc(&mut rng, enc_key_gen);

        let num_enc_keys = 2;
        let num_mediators = 2;
        let num_public_enc_keys = 1;

        let keys_enc = (0..num_enc_keys)
            .map(|_| keygen_enc(&mut rng, enc_key_gen))
            .collect::<Vec<_>>();
        let keys_mediator = (0..num_mediators)
            .map(|_| keygen_sig(&mut rng, sig_key_gen))
            .collect::<Vec<_>>();
        let keys_public_enc = (0..num_public_enc_keys)
            .map(|_| keygen_enc(&mut rng, enc_key_gen))
            .collect::<Vec<_>>();

        let amount = 100;
        let asset_id = 1;
        let nonce = b"test-nonce";

        let enc_keys: Vec<_> = keys_enc.iter().map(|(_, k)| k.0).collect();
        let med_keys: Vec<_> = keys_mediator.iter().map(|(_, k)| k.0).collect();
        let public_enc_keys: Vec<_> = keys_public_enc.iter().map(|(_, k)| k.0).collect();

        let leg = Leg::new(
            pk_s_e.0,
            pk_r_e.0,
            amount,
            asset_id,
            enc_keys.clone(),
            med_keys.clone(),
            public_enc_keys.clone(),
        )
        .unwrap();

        for visibility in [
            PartyVisibility::FullVisibility,
            PartyVisibility::NoVisibility,
            PartyVisibility::OnlySenderSeesReceiver,
            PartyVisibility::OnlyReceiverSeesSender,
        ] {
            let (leg_enc, leg_enc_rand) = leg
                .encrypt(
                    &mut rng,
                    LegEncConfig {
                        visibility,
                        reveal_asset_id: true,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();

            assert!(leg_enc.is_asset_id_revealed());
            assert_eq!(leg_enc.party_visibility(), visibility);
            assert_eq!(
                leg_enc.leg_enc_core_and_eph_keys.eph_pk_s.r2.is_some(),
                visibility.sender_sees_receiver()
            );
            assert_eq!(
                leg_enc.leg_enc_core_and_eph_keys.eph_pk_r.r1.is_some(),
                visibility.receiver_sees_sender()
            );

            let clock = Instant::now();
            let proof = PublicAssetLegCreationProof::<PallasConfig>::new(
                &mut rng,
                leg.clone(),
                leg_enc.clone(),
                leg_enc_rand,
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            )
            .unwrap();
            let prover_time = clock.elapsed();

            let proof_size = proof.compressed_size();

            let clock = Instant::now();
            proof
                .verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                )
                .unwrap();
            let verifier_time = clock.elapsed();

            let clock = Instant::now();
            let mut rmc = RandomizedMultChecker::new(ark_pallas::Fr::rand(&mut rng));
            proof
                .verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    Some(&mut rmc),
                )
                .unwrap();
            rmc.verify().unwrap();
            let verifier_time_rmc = clock.elapsed();

            println!("For public asset leg proof (visibility = {:?})", visibility);
            println!("total proof size = {}", proof_size);
            println!("total prover time = {:?}", prover_time);
            println!("verifier time (regular) = {:?}", verifier_time);
            println!("verifier time (RMC) = {:?}", verifier_time_rmc);
        }

        let (leg_enc, leg_enc_rand) = leg
            .encrypt(
                &mut rng,
                LegEncConfig {
                    visibility: PartyVisibility::FullVisibility,
                    reveal_asset_id: true,
                },
                enc_key_gen,
                enc_gen,
            )
            .unwrap();
        let proof = PublicAssetLegCreationProof::<PallasConfig>::new(
            &mut rng,
            leg.clone(),
            leg_enc.clone(),
            leg_enc_rand,
            nonce,
            &leaf_level_pc_gens,
            &leaf_level_bp_gens,
            enc_key_gen,
            enc_gen,
        )
        .unwrap();

        // Reject any proof where r4 related terms are set
        for i in 0..4 {
            let mut wrong = leg_enc.clone();
            match i {
                0 => wrong.leg_enc_core_and_eph_keys.eph_pk_s.r4 = Some(enc_key_gen),
                1 => wrong.leg_enc_core_and_eph_keys.eph_pk_r.r4 = Some(enc_key_gen),
                2 => wrong.eph_pk_enc_keys[0].r4 = Some(enc_key_gen),
                _ => wrong.eph_pk_public_enc_keys[0].r4 = Some(enc_key_gen),
            }
            assert!(
                proof
                    .verify(
                        &mut rng,
                        wrong,
                        asset_id,
                        enc_keys.clone(),
                        public_enc_keys.clone(),
                        nonce,
                        &leaf_level_pc_gens,
                        &leaf_level_bp_gens,
                        enc_key_gen,
                        enc_gen,
                        None,
                    )
                    .is_err()
            );
        }
    }

    #[test]
    fn batch_public_asset_leg_verification() {
        let mut rng = rand::thread_rng();

        const NUM_GENS: usize = 1 << 13;
        const BATCH_SIZE: usize = 5;

        let label = b"test";
        let sig_key_gen = hash_to_pallas(label, b"sig-key-g").into();
        let enc_key_gen = hash_to_pallas(label, b"enc-key-g").into();
        let enc_gen = hash_to_pallas(label, b"enc-key-h").into();

        let leaf_level_pc_gens = PedersenGens::<Affine<PallasConfig>>::default();
        let leaf_level_bp_gens = BulletproofGens::<Affine<PallasConfig>>::new(NUM_GENS as u32, 1);

        // Setup common encryption and mediator keys
        let num_enc_keys = 3;
        let num_mediators = 2;
        let num_public_enc_keys = 2;

        let keys_enc = (0..num_enc_keys)
            .map(|_| keygen_enc(&mut rng, enc_key_gen))
            .collect::<Vec<_>>();
        let keys_mediator = (0..num_mediators)
            .map(|_| keygen_sig(&mut rng, sig_key_gen))
            .collect::<Vec<_>>();
        let keys_public_enc = (0..num_public_enc_keys)
            .map(|_| keygen_enc(&mut rng, enc_key_gen))
            .collect::<Vec<_>>();

        let enc_keys: Vec<_> = keys_enc.iter().map(|(_, k)| k.0).collect();
        let med_keys: Vec<_> = keys_mediator.iter().map(|(_, k)| k.0).collect();
        let public_enc_keys: Vec<_> = keys_public_enc.iter().map(|(_, k)| k.0).collect();

        // Create multiple legs and proofs
        let mut legs = Vec::new();
        let mut leg_encs = Vec::new();
        let mut proofs = Vec::new();
        let mut nonces = Vec::new();

        let proving_clock = Instant::now();
        for i in 0..BATCH_SIZE {
            let (_, pk_s_e) = keygen_enc(&mut rng, enc_key_gen);
            let (_, pk_r_e) = keygen_enc(&mut rng, enc_key_gen);

            let amount = 100 * (i as u64 + 1);
            let asset_id = i as u32 + 1;
            let nonce = format!("batch-nonce-{}", i).into_bytes();

            let leg = Leg::new(
                pk_s_e.0,
                pk_r_e.0,
                amount,
                asset_id,
                enc_keys.clone(),
                med_keys.clone(),
                public_enc_keys.clone(),
            )
            .unwrap();

            let (leg_enc, leg_enc_rand) = leg
                .encrypt(
                    &mut rng,
                    LegEncConfig {
                        visibility: if i % 2 == 0 {
                            PartyVisibility::FullVisibility
                        } else {
                            PartyVisibility::NoVisibility
                        },
                        reveal_asset_id: true,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();

            let proof = PublicAssetLegCreationProof::<PallasConfig>::new(
                &mut rng,
                leg.clone(),
                leg_enc.clone(),
                leg_enc_rand,
                &nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            )
            .unwrap();

            legs.push(leg);
            leg_encs.push(leg_enc);
            proofs.push(proof);
            nonces.push(nonce);
        }
        let total_proving_time = proving_clock.elapsed();

        let total_proof_size: usize = proofs.iter().map(|p| p.compressed_size()).sum();

        let individual_verify_clock = Instant::now();
        for i in 0..BATCH_SIZE {
            proofs[i]
                .verify(
                    &mut rng,
                    leg_encs[i].clone(),
                    leg_encs[i].asset_id().unwrap(),
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    &nonces[i],
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                )
                .unwrap();
        }
        let individual_verify_time = individual_verify_clock.elapsed();

        let rmc_verify_clock = Instant::now();
        let mut rmc = RandomizedMultChecker::new(Fr::rand(&mut rng));
        let mut tuples = Vec::new();

        // Collect verification tuples (can be done in parallel)
        for i in 0..BATCH_SIZE {
            let tuple = proofs[i]
                .verify_and_return_tuples(
                    leg_encs[i].clone(),
                    leg_encs[i].asset_id().unwrap(),
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    &nonces[i],
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    &mut rng,
                    Some(&mut rmc),
                )
                .unwrap();
            tuples.push(tuple);
        }

        for tuple in tuples {
            add_verification_tuple_to_rmc(
                tuple,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                &mut rmc,
            )
            .unwrap();
        }

        rmc.verify().unwrap();
        let rmc_verify_time = rmc_verify_clock.elapsed();

        println!(
            "For {} public asset leg proofs, total proof size = {}",
            BATCH_SIZE, total_proof_size
        );
        println!("total prover time = {:?}", total_proving_time);
        println!("verifier time (individual) = {:?}", individual_verify_time);
        println!("verifier time (with RMC) = {:?}", rmc_verify_time);
    }

    #[test]
    fn combined_public_asset_leg_verification() {
        // Unlike batch_* (independent proofs, only the final mult-check batched), here all
        // BATCH_SIZE leg proofs share one prover/transcript and a single aggregated R1CS proof.
        let mut rng = rand::thread_rng();

        const NUM_GENS: usize = 1 << 13;
        const BATCH_SIZE: usize = 3;

        let label = b"test";
        let sig_key_gen = hash_to_pallas(label, b"sig-key-g").into();
        let enc_key_gen = hash_to_pallas(label, b"enc-key-g").into();
        let enc_gen = hash_to_pallas(label, b"enc-key-h").into();

        let leaf_level_pc_gens = PedersenGens::<Affine<PallasConfig>>::default();
        let leaf_level_bp_gens = BulletproofGens::<Affine<PallasConfig>>::new(NUM_GENS as u32, 1);

        let asset_id = 1;
        let nonce = b"combined-nonce";

        // Setup common encryption and mediator keys
        let num_enc_keys = 3;
        let num_mediators = 2;
        let num_public_enc_keys = 2;

        let keys_enc = (0..num_enc_keys)
            .map(|_| keygen_enc(&mut rng, enc_key_gen))
            .collect::<Vec<_>>();
        let keys_mediator = (0..num_mediators)
            .map(|_| keygen_sig(&mut rng, sig_key_gen))
            .collect::<Vec<_>>();
        let keys_public_enc = (0..num_public_enc_keys)
            .map(|_| keygen_enc(&mut rng, enc_key_gen))
            .collect::<Vec<_>>();

        let enc_keys: Vec<_> = keys_enc.iter().map(|(_, k)| k.0).collect();
        let med_keys: Vec<_> = keys_mediator.iter().map(|(_, k)| k.0).collect();
        let public_enc_keys: Vec<_> = keys_public_enc.iter().map(|(_, k)| k.0).collect();

        let mut legs = Vec::with_capacity(BATCH_SIZE);
        let mut leg_encs = Vec::with_capacity(BATCH_SIZE);
        let mut leg_enc_rands = Vec::with_capacity(BATCH_SIZE);

        for i in 0..BATCH_SIZE {
            let amount = 1000;

            let (_, pk_s_e) = keygen_enc(&mut rng, enc_key_gen);
            let (_, pk_r_e) = keygen_enc(&mut rng, enc_key_gen);

            let leg = Leg::new(
                pk_s_e.0,
                pk_r_e.0,
                amount,
                asset_id,
                enc_keys.clone(),
                med_keys.clone(),
                public_enc_keys.clone(),
            )
            .unwrap();

            let (leg_enc, leg_enc_rand) = leg
                .encrypt(
                    &mut rng,
                    LegEncConfig {
                        visibility: if i % 2 == 0 {
                            PartyVisibility::FullVisibility
                        } else {
                            PartyVisibility::NoVisibility
                        },
                        reveal_asset_id: true,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();

            legs.push(leg);
            leg_encs.push(leg_enc);
            leg_enc_rands.push(leg_enc_rand);
        }

        let combined_prove_clock = Instant::now();
        let transcript = MerlinTranscript::new(PUBLIC_ASSET_LEG_PROOF_TXN_LABEL);
        let mut prover = Prover::new(&leaf_level_pc_gens, transcript);

        let mut proofs = Vec::with_capacity(BATCH_SIZE);
        for i in 0..BATCH_SIZE {
            let proof = PublicAssetLegCreationProof::<PallasConfig>::new_with_given_prover(
                &mut rng,
                legs[i].clone(),
                leg_encs[i].clone(),
                leg_enc_rands[i].clone(),
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
                &mut prover,
            )
            .unwrap();
            proofs.push(proof);
        }

        let r1cs_proof = prover
            .prove_with_rng(&leaf_level_bp_gens, &mut rng)
            .unwrap();
        for proof in &mut proofs {
            proof.r1cs_proof = Some(r1cs_proof.clone());
        }
        let combined_prove_time = combined_prove_clock.elapsed();

        let total_proof_size: usize = proofs.iter().map(|p| p.compressed_size()).sum();

        let combined_verify_clock = Instant::now();
        let verifier_transcript = MerlinTranscript::new(PUBLIC_ASSET_LEG_PROOF_TXN_LABEL);
        let mut verifier = Verifier::new(verifier_transcript);

        for i in 0..BATCH_SIZE {
            proofs[i]
                .verify_sigma_protocols_and_enforce_constraints(
                    leg_encs[i].clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    &mut verifier,
                    None,
                )
                .unwrap();
        }

        let tuple = verifier
            .verification_scalars_and_points_with_rng(&r1cs_proof, &mut rng)
            .unwrap();

        verify_given_verification_tuple(tuple, &leaf_level_pc_gens, &leaf_level_bp_gens).unwrap();

        let combined_verify_time = combined_verify_clock.elapsed();

        println!(
            "For {} public asset leg proofs (combined), total proof size = {}",
            BATCH_SIZE, total_proof_size
        );
        println!("total prover time (combined) = {:?}", combined_prove_time);
        println!("verifier time (combined) = {:?}", combined_verify_time);
    }

    #[test]
    fn revealed_asset_auditor_keys_are_caller_trusted_not_bound_to_asset_id() {
        // The public-asset proof verifies against the auditor keys supplied by the caller.
        // A mismatched key set still fails because it no longer matches the encrypted leg.
        let mut rng = rand::thread_rng();
        const NUM_GENS: usize = 1 << 13;
        let label = b"test";
        let sig_key_gen = hash_to_pallas(label, b"sig-key-g").into();
        let enc_key_gen = hash_to_pallas(label, b"enc-key-g").into();
        let enc_gen = hash_to_pallas(label, b"enc-key-h").into();
        let leaf_level_pc_gens = PedersenGens::<Affine<PallasConfig>>::default();
        let leaf_level_bp_gens = BulletproofGens::<Affine<PallasConfig>>::new(NUM_GENS as u32, 1);
        let (_, pk_s_e) = keygen_enc(&mut rng, enc_key_gen);
        let (_, pk_r_e) = keygen_enc(&mut rng, enc_key_gen);
        let asset_id = 1;
        let nonce = b"test-nonce";
        // Use one key set to build the leg.
        let attacker_audit = keygen_enc(&mut rng, enc_key_gen);
        let attacker_med = keygen_sig(&mut rng, sig_key_gen);
        let attacker_enc_keys: Vec<_> = vec![attacker_audit.1.0];
        let attacker_med_keys: Vec<_> = vec![attacker_med.1.0];
        let public_enc_keys: Vec<Affine<PallasConfig>> = vec![];
        let leg = Leg::new(
            pk_s_e.0,
            pk_r_e.0,
            100u64,
            asset_id,
            attacker_enc_keys.clone(),
            attacker_med_keys.clone(),
            public_enc_keys.clone(),
        )
        .unwrap();
        let (leg_enc, leg_enc_rand) = leg
            .encrypt(
                &mut rng,
                LegEncConfig {
                    visibility: PartyVisibility::FullVisibility,
                    reveal_asset_id: true,
                },
                enc_key_gen,
                enc_gen,
            )
            .unwrap();
        assert!(leg_enc.is_asset_id_revealed());
        let proof = PublicAssetLegCreationProof::<PallasConfig>::new(
            &mut rng,
            leg.clone(),
            leg_enc.clone(),
            leg_enc_rand,
            nonce,
            &leaf_level_pc_gens,
            &leaf_level_bp_gens,
            enc_key_gen,
            enc_gen,
        )
        .unwrap();
        // Verifying with the same key set succeeds.
        assert!(
            proof
                .verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    attacker_enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                )
                .is_ok(),
            "TRUST-BOUNDARY: dart-bp verify must accept whatever key set the caller passes"
        );
        // Verifying with a different key set fails.
        let registry_audit = keygen_enc(&mut rng, enc_key_gen);
        let registry_enc_keys: Vec<_> = vec![registry_audit.1.0];
        assert!(
            proof
                .verify(
                    &mut rng,
                    leg_enc,
                    asset_id,
                    registry_enc_keys,
                    public_enc_keys,
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                )
                .is_err(),
            "registry-key lookup is the sole guard: wrong key set must be rejected"
        );
    }

    #[test]
    fn public_asset_leg_proof_same_sender_and_receiver() {
        let mut rng = rand::thread_rng();

        let label = b"test";
        let enc_key_gen = hash_to_pallas(label, b"enc-key-g").into();
        let enc_gen = hash_to_pallas(label, b"enc-key-h").into();

        let leaf_level_pc_gens = PedersenGens::<Affine<PallasConfig>>::default();
        let leaf_level_bp_gens = BulletproofGens::<Affine<PallasConfig>>::new(1 << 13, 1);

        let (_, pk_e) = keygen_enc(&mut rng, enc_key_gen);
        let enc_keys = vec![keygen_enc(&mut rng, enc_key_gen).1.0];
        let public_enc_keys = vec![keygen_enc(&mut rng, enc_key_gen).1.0];

        let amount = 100;
        let asset_id = 1;
        let nonce = b"test-nonce";

        let leg = Leg::new(
            pk_e.0,
            pk_e.0,
            amount,
            asset_id,
            enc_keys.clone(),
            vec![],
            public_enc_keys.clone(),
        )
        .unwrap();

        for visibility in [
            PartyVisibility::FullVisibility,
            PartyVisibility::NoVisibility,
            PartyVisibility::OnlySenderSeesReceiver,
            PartyVisibility::OnlyReceiverSeesSender,
        ] {
            let (leg_enc, leg_enc_rand) = leg
                .encrypt(
                    &mut rng,
                    LegEncConfig {
                        visibility,
                        reveal_asset_id: true,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();
            let proof = PublicAssetLegCreationProof::<PallasConfig>::new(
                &mut rng,
                leg.clone(),
                leg_enc.clone(),
                leg_enc_rand,
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            )
            .unwrap();
            proof
                .verify(
                    &mut rng,
                    leg_enc,
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                )
                .unwrap();
        }
    }

    #[cfg(feature = "nightly_mocking_tests")]
    mod mocking_tests {
        use super::*;
        use crate::keys::{keygen_enc, keygen_sig};
        use bulletproofs::hash_to_curve_pasta::hash_to_pallas;
        use mocktopus::mocking::{MockResult, Mockable};

        struct MockGuard {
            clear_fn: fn(),
        }

        impl MockGuard {
            fn new(clear_fn: fn()) -> Self {
                Self { clear_fn }
            }
        }

        impl Drop for MockGuard {
            fn drop(&mut self) {
                (self.clear_fn)();
            }
        }

        fn clear_amount_ciphertext_proto_mock() {
            PublicAssetLegCreationProof::<PallasConfig>::amount_ciphertext_proto.clear_mock();
        }

        fn clear_amount_and_randomness_commitment_mock() {
            PublicAssetLegCreationProof::<PallasConfig>::amount_and_randomness_commitment
                .clear_mock();
        }

        fn setup_public_asset_leg_fixture(
            rng: &mut rand::rngs::ThreadRng,
        ) -> (
            Leg<Affine<PallasConfig>>,
            LegEncryption<Affine<PallasConfig>>,
            LegEncryptionRandomness<ark_pallas::Fr>,
            Vec<Affine<PallasConfig>>,
            Vec<Affine<PallasConfig>>,
            PedersenGens<Affine<PallasConfig>>,
            BulletproofGens<Affine<PallasConfig>>,
            Affine<PallasConfig>,
            Affine<PallasConfig>,
        ) {
            const NUM_GENS: usize = 1 << 13;

            let label = b"pub-asset-mocking";
            let sig_key_gen = hash_to_pallas(label, b"sig-key-g").into();
            let enc_key_gen = hash_to_pallas(label, b"enc-key-g").into();
            let enc_gen = hash_to_pallas(label, b"enc-key-h").into();

            let leaf_level_pc_gens = PedersenGens::<Affine<PallasConfig>>::default();
            let leaf_level_bp_gens =
                BulletproofGens::<Affine<PallasConfig>>::new(NUM_GENS as u32, 1);

            let (_, pk_s_e) = keygen_enc(rng, enc_key_gen);
            let (_, pk_r_e) = keygen_enc(rng, enc_key_gen);

            let num_enc_keys = 2;
            let num_mediators = 1;
            let num_public_enc_keys = 1;

            let keys_enc = (0..num_enc_keys)
                .map(|_| keygen_enc(rng, enc_key_gen))
                .collect::<Vec<_>>();
            let keys_mediator = (0..num_mediators)
                .map(|_| keygen_sig(rng, sig_key_gen))
                .collect::<Vec<_>>();
            let keys_public_enc = (0..num_public_enc_keys)
                .map(|_| keygen_enc(rng, enc_key_gen))
                .collect::<Vec<_>>();

            let enc_keys: Vec<_> = keys_enc.iter().map(|(_, k)| k.0).collect();
            let med_keys: Vec<_> = keys_mediator.iter().map(|(_, k)| k.0).collect();
            let public_enc_keys: Vec<_> = keys_public_enc.iter().map(|(_, k)| k.0).collect();

            let leg = Leg::new(
                pk_s_e.0,
                pk_r_e.0,
                100,
                1,
                enc_keys.clone(),
                med_keys.clone(),
                public_enc_keys.clone(),
            )
            .unwrap();

            let (leg_enc, leg_enc_rand) = leg
                .encrypt(
                    rng,
                    LegEncConfig {
                        visibility: PartyVisibility::FullVisibility,
                        reveal_asset_id: true,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();

            (
                leg,
                leg_enc,
                leg_enc_rand,
                enc_keys,
                public_enc_keys,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            )
        }

        fn assert_public_asset_leg_verify_fails_with_rmc(
            proof: &PublicAssetLegCreationProof<PallasConfig>,
            rng: &mut impl CryptoRngCore,
            leg_enc: LegEncryption<Affine<PallasConfig>>,
            asset_id: AssetId,
            enc_keys: Vec<Affine<PallasConfig>>,
            public_enc_keys: Vec<Affine<PallasConfig>>,
            nonce: &[u8],
            leaf_level_pc_gens: &PedersenGens<Affine<PallasConfig>>,
            leaf_level_bp_gens: &BulletproofGens<Affine<PallasConfig>>,
            enc_key_gen: Affine<PallasConfig>,
            enc_gen: Affine<PallasConfig>,
        ) {
            let verify_without_rmc = proof.verify(
                rng,
                leg_enc.clone(),
                asset_id,
                enc_keys.clone(),
                public_enc_keys.clone(),
                nonce,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
                None,
            );

            let mut rmc = RandomizedMultChecker::new(ark_pallas::Fr::rand(rng));
            let verify_result = proof.verify(
                rng,
                leg_enc,
                asset_id,
                enc_keys,
                public_enc_keys,
                nonce,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
                Some(&mut rmc),
            );
            let rmc_result = rmc.verify();
            assert!(
                matches!(
                    verify_without_rmc,
                    Err(Error::ProofVerificationError(_) | Error::SchnorrError(_))
                ) || verify_result.is_err()
                    || rmc_result.is_err()
            );
        }

        #[test]
        fn public_asset_leg_with_mocked_amount_ciphertext_fails_verification() {
            // Prover encrypts amount+1 in the amount ciphertext while the rest of the proof commits
            // to the real amount; the verifier must catch the mismatch and reject.
            let mut rng = rand::thread_rng();
            let nonce = b"test-nonce";

            let (
                leg,
                leg_enc,
                leg_enc_rand,
                enc_keys,
                public_enc_keys,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            ) = setup_public_asset_leg_fixture(&mut rng);
            let asset_id = leg_enc.asset_id().unwrap();

            let mocked_amount_u64 = (leg.core.amount + 1) as u64;
            let mocked_amount = ark_pallas::Fr::from(mocked_amount_u64);

            PublicAssetLegCreationProof::<PallasConfig>::amount_ciphertext_proto.mock_safe(
                move |r_3, r_3_blinding, _amount, amount_blinding, enc_key_gen, enc_gen| {
                    MockResult::Return(PokPedersenCommitmentProtocol::init(
                        r_3,
                        r_3_blinding,
                        &enc_key_gen,
                        mocked_amount,
                        amount_blinding,
                        &enc_gen,
                    ))
                },
            );
            PublicAssetLegCreationProof::<PallasConfig>::amount_and_randomness_commitment
                .mock_safe(
                    move |_,
                          _,
                          amount_blinding,
                          r_1,
                          r_2,
                          r_3,
                          r_1_inv,
                          r_2_inv,
                          r_3_r_1_inv,
                          r_3_r_2_inv,
                          r_5,
                          r_5_r_1_inv,
                          r_6,
                          r_6_r_2_inv,
                          r_2_r_1_inv,
                          r_1_r_2_inv,
                          r_1_blinding,
                          r_2_blinding,
                          r_3_blinding,
                          r_1_inv_blinding,
                          r_2_inv_blinding,
                          r_3_r_1_inv_blinding,
                          r_3_r_2_inv_blinding,
                          r_5_blinding,
                          r_5_r_1_inv_blinding,
                          r_6_blinding,
                          r_6_r_2_inv_blinding,
                          r_2_r_1_inv_blinding,
                          r_1_r_2_inv_blinding,
                          comm_r_i_blinding,
                          t_comm_r_i_amount_blinding,
                          sender_sees_receiver,
                          receiver_sees_sender,
                          leaf_level_pc_gens,
                          leaf_level_bp_gens,
                          prover| {
                        let mut wits = vec![
                            mocked_amount,
                            r_1,
                            r_2,
                            r_3,
                            r_1_inv,
                            r_2_inv,
                            r_3_r_1_inv,
                            r_3_r_2_inv,
                            r_5,
                            r_5_r_1_inv,
                            r_6,
                            r_6_r_2_inv,
                        ];
                        if sender_sees_receiver {
                            wits.push(r_2_r_1_inv.unwrap());
                        }
                        if receiver_sees_sender {
                            wits.push(r_1_r_2_inv.unwrap());
                        }

                        let (comm_r_i_amount, vars) =
                            prover.commit_vec(&wits, comm_r_i_blinding, leaf_level_bp_gens);

                        if let Err(e) =
                            PublicAssetLegCreationProof::<PallasConfig>::enforce_constraints(
                                prover,
                                Some(mocked_amount_u64),
                                vars,
                                sender_sees_receiver,
                                receiver_sees_sender,
                            )
                        {
                            return MockResult::Return(Err(e));
                        }

                        let mut blindings = vec![
                            t_comm_r_i_amount_blinding,
                            amount_blinding,
                            r_1_blinding,
                            r_2_blinding,
                            r_3_blinding,
                            r_1_inv_blinding,
                            r_2_inv_blinding,
                            r_3_r_1_inv_blinding,
                            r_3_r_2_inv_blinding,
                            r_5_blinding,
                            r_5_r_1_inv_blinding,
                            r_6_blinding,
                            r_6_r_2_inv_blinding,
                        ];
                        if sender_sees_receiver {
                            blindings.push(r_2_r_1_inv_blinding.unwrap());
                        }
                        if receiver_sees_sender {
                            blindings.push(r_1_r_2_inv_blinding.unwrap());
                        }

                        let t_comm_r_i_amount = SchnorrCommitment::new(
                            &PublicAssetLegCreationProof::<PallasConfig>::bp_gens(
                                sender_sees_receiver,
                                receiver_sees_sender,
                                leaf_level_pc_gens,
                                leaf_level_bp_gens,
                            ),
                            blindings,
                        );

                        MockResult::Return(Ok((comm_r_i_amount, t_comm_r_i_amount)))
                    },
                );

            // Using & to prevent dropping immediately and clearing the mock
            let _ = &MockGuard::new(clear_amount_ciphertext_proto_mock);
            let _ = &MockGuard::new(clear_amount_and_randomness_commitment_mock);

            let proof = PublicAssetLegCreationProof::<PallasConfig>::new(
                &mut rng,
                leg,
                leg_enc.clone(),
                leg_enc_rand,
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            )
            .unwrap();

            assert_public_asset_leg_verify_fails_with_rmc(
                &proof,
                &mut rng,
                leg_enc,
                asset_id,
                enc_keys,
                public_enc_keys,
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            );
        }
    }

    // Run these tests as cargo test --features=ignore_prover_input_sanitation input_sanitation_disabled

    #[cfg(feature = "ignore_prover_input_sanitation")]
    mod input_sanitation_disabled {
        use super::*;
        use crate::keys::{keygen_enc, keygen_sig};

        fn assert_public_asset_leg_verify_fails_with_rmc(
            proof: &PublicAssetLegCreationProof<PallasConfig>,
            rng: &mut impl CryptoRngCore,
            leg_enc: LegEncryption<Affine<PallasConfig>>,
            asset_id: AssetId,
            enc_keys: Vec<Affine<PallasConfig>>,
            public_enc_keys: Vec<Affine<PallasConfig>>,
            nonce: &[u8],
            leaf_level_pc_gens: &PedersenGens<Affine<PallasConfig>>,
            leaf_level_bp_gens: &BulletproofGens<Affine<PallasConfig>>,
            enc_key_gen: Affine<PallasConfig>,
            enc_gen: Affine<PallasConfig>,
        ) {
            let mut rmc = RandomizedMultChecker::new(ark_pallas::Fr::rand(rng));
            let verify_result = proof.verify(
                rng,
                leg_enc,
                asset_id,
                enc_keys,
                public_enc_keys,
                nonce,
                leaf_level_pc_gens,
                leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
                Some(&mut rmc),
            );
            let rmc_result = rmc.verify();
            assert!(
                matches!(
                    verify_result,
                    Err(Error::ProofVerificationError(_) | Error::SchnorrError(_))
                ) || rmc_result.is_err()
            );
        }

        #[test]
        fn public_asset_leg_proof_verifier_error_paths() {
            // Feed an otherwise-valid proof mismatched public inputs - asset-id hidden when it was
            // proven revealed, too few enc/mediator keys, empty public keys - and check each is rejected.
            let mut rng = rand::thread_rng();
            const NUM_GENS: usize = 1 << 13;

            let label = b"pub-asset-errors";
            let sig_key_gen = hash_to_pallas(label, b"sig-key-g").into();
            let enc_key_gen = hash_to_pallas(label, b"enc-key-g").into();
            let enc_gen = hash_to_pallas(label, b"enc-key-h").into();

            let leaf_level_pc_gens = PedersenGens::<Affine<PallasConfig>>::default();
            let leaf_level_bp_gens =
                BulletproofGens::<Affine<PallasConfig>>::new(NUM_GENS as u32, 1);

            let (_, pk_s_e) = keygen_enc(&mut rng, enc_key_gen);
            let (_, pk_r_e) = keygen_enc(&mut rng, enc_key_gen);

            let num_enc_keys = 2;
            let num_mediators = 1;
            let num_public_enc_keys = 1;

            let keys_enc = (0..num_enc_keys)
                .map(|_| keygen_enc(&mut rng, enc_key_gen))
                .collect::<Vec<_>>();
            let keys_mediator = (0..num_mediators)
                .map(|_| keygen_sig(&mut rng, sig_key_gen))
                .collect::<Vec<_>>();
            let keys_public_enc = (0..num_public_enc_keys)
                .map(|_| keygen_enc(&mut rng, enc_key_gen))
                .collect::<Vec<_>>();

            let amount = 100;
            let asset_id = 1;
            let nonce = b"test-nonce";

            let enc_keys: Vec<_> = keys_enc.iter().map(|(_, k)| k.0).collect();
            let med_keys: Vec<_> = keys_mediator.iter().map(|(_, k)| k.0).collect();
            let public_enc_keys: Vec<_> = keys_public_enc.iter().map(|(_, k)| k.0).collect();

            let leg = Leg::new(
                pk_s_e.0,
                pk_r_e.0,
                amount,
                asset_id,
                enc_keys.clone(),
                med_keys.clone(),
                public_enc_keys.clone(),
            )
            .unwrap();

            let (leg_enc, leg_enc_rand) = leg
                .encrypt(
                    &mut rng,
                    LegEncConfig {
                        visibility: PartyVisibility::FullVisibility,
                        reveal_asset_id: true,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();

            let proof = PublicAssetLegCreationProof::<PallasConfig>::new(
                &mut rng,
                leg.clone(),
                leg_enc.clone(),
                leg_enc_rand,
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            )
            .unwrap();

            proof
                .verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                )
                .unwrap();

            let (leg_enc_hidden, _) = leg
                .encrypt(
                    &mut rng,
                    LegEncConfig {
                        visibility: PartyVisibility::FullVisibility,
                        reveal_asset_id: false,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();
            assert_err!(
                proof.verify(
                    &mut rng,
                    leg_enc_hidden.clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                ),
                Error::ProofVerificationError(_),
                "asset-id is hidden in leg encryption"
            );
            assert_public_asset_leg_verify_fails_with_rmc(
                &proof,
                &mut rng,
                leg_enc_hidden,
                asset_id,
                enc_keys.clone(),
                public_enc_keys.clone(),
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            );

            let mut wrong_enc_keys = enc_keys.clone();
            wrong_enc_keys.pop();
            assert_err!(
                proof.verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    wrong_enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                ),
                Error::ProofVerificationError(_),
                "resp_eph_pk_enc.len() != enc_keys.len()"
            );
            assert_public_asset_leg_verify_fails_with_rmc(
                &proof,
                &mut rng,
                leg_enc.clone(),
                asset_id,
                wrong_enc_keys,
                public_enc_keys.clone(),
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            );

            // Mediator entries are not created when asset-id is revealed.
            let mut leg_enc_with_mediators = leg_enc.clone();
            leg_enc_with_mediators.mediators = Some(vec![]);
            assert_err!(
                proof.verify(
                    &mut rng,
                    leg_enc_with_mediators,
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                ),
                Error::ProofVerificationError(_),
                "mediators must be absent when asset-id is revealed"
            );

            let wrong_public_enc_keys: Vec<_> = vec![];
            assert_err!(
                proof.verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    enc_keys.clone(),
                    wrong_public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                ),
                Error::ProofVerificationError(_),
                "resp_eph_pk_public_enc.len() != public_enc_keys.len()"
            );
            assert_public_asset_leg_verify_fails_with_rmc(
                &proof,
                &mut rng,
                leg_enc.clone(),
                asset_id,
                enc_keys.clone(),
                wrong_public_enc_keys,
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            );

            let mut missing_cross_pk_proof = proof.clone();
            missing_cross_pk_proof.resp_eph_pk_s_r = None;
            assert_err!(
                missing_cross_pk_proof.verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                ),
                Error::ProofVerificationError(_),
                "resp_eph_pk_s_r presence must match sender-sees-receiver visibility"
            );
            assert_public_asset_leg_verify_fails_with_rmc(
                &missing_cross_pk_proof,
                &mut rng,
                leg_enc.clone(),
                asset_id,
                enc_keys.clone(),
                public_enc_keys.clone(),
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            );

            let extra_cross_pk_proof = proof.clone();
            let (leg_enc_no_cross, _) = leg
                .encrypt(
                    &mut rng,
                    LegEncConfig {
                        visibility: PartyVisibility::NoVisibility,
                        reveal_asset_id: true,
                    },
                    enc_key_gen,
                    enc_gen,
                )
                .unwrap();
            assert_err!(
                extra_cross_pk_proof.verify(
                    &mut rng,
                    leg_enc_no_cross.clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                ),
                Error::ProofVerificationError(_),
                "resp_eph_pk_s_r presence must match sender-sees-receiver visibility"
            );
            assert_public_asset_leg_verify_fails_with_rmc(
                &extra_cross_pk_proof,
                &mut rng,
                leg_enc_no_cross.clone(),
                asset_id,
                enc_keys.clone(),
                public_enc_keys.clone(),
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            );

            let mut short_resp_proof = proof.clone();
            short_resp_proof.resp_comm_r_i_amount.0.pop();
            short_resp_proof.resp_comm_r_i_amount.0.pop();
            short_resp_proof.resp_comm_r_i_amount.0.pop();
            assert_err!(
                short_resp_proof.verify(
                    &mut rng,
                    leg_enc.clone(),
                    asset_id,
                    enc_keys.clone(),
                    public_enc_keys.clone(),
                    nonce,
                    &leaf_level_pc_gens,
                    &leaf_level_bp_gens,
                    enc_key_gen,
                    enc_gen,
                    None,
                ),
                Error::ProofVerificationError(_),
                "resp_comm_r_i_amount response length is"
            );
            assert_public_asset_leg_verify_fails_with_rmc(
                &short_resp_proof,
                &mut rng,
                leg_enc.clone(),
                asset_id,
                enc_keys.clone(),
                public_enc_keys,
                nonce,
                &leaf_level_pc_gens,
                &leaf_level_bp_gens,
                enc_key_gen,
                enc_gen,
            );
        }
    }
}
