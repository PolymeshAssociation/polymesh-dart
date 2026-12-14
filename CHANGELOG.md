# Changelog

## Unreleased

### Mediator affirmation binds the leg

Mediator affirmation proofs bind the leg's `LegEncryptionCore` and the ephemeral public keys of all its asset encryption keys (`LegEncryption::eph_pk_enc_keys`). A signer such as a hardware wallet can then decrypt and display the leg from the same data the proof is bound to. Previously the hidden asset-id proof was bound only to the mediator entry, and the revealed asset-id proof only to the decision and nonce.

Proofs created before this change no longer verify. The serialized form of the proofs is unchanged.

#### `polymesh-dart-bp`

- `leg::mediator::MediatorTxnProof::{new, new_with_given_transcript, verify, verify_with_given_transcript}` take `core: &LegEncryptionCore<G>` and `eph_pk_enc_keys: &[EphemeralPublicKey<G>]` before `med: &MediatorEncryption<G>`. Both prover and verifier return an error when `core` has a revealed asset-id.
- `leg::mediator::PublicAssetMediatorTxnProof::{new, new_with_given_transcript}` take `med_index: usize` after `mediator_sk`, and `core` and `eph_pk_enc_keys` after `nonce`. `verify` and `verify_with_given_transcript` take `med_index` first, and `core` and `eph_pk_enc_keys` after `nonce`. Both prover and verifier return an error when `core` has a hidden asset-id. The transcript now binds `med_index`.
- New transcript label `ENC_KEYS_EPH_PK_LABEL`.

#### `polymesh-dart`

- `MediatorAffirmationProof::new` and `new_with_context` take `leg_enc: &LegEncrypted` instead of `&MediatorEncryption`, and choose the hidden or revealed asset-id proof from the leg.
- `MediatorAffirmationProof::new_revealed` and `new_revealed_with_context` are removed. Use `new` and `new_with_context`.
- `MediatorAffirmationProof::verify` and `verify_with_context` take `leg_enc: &LegEncrypted` and `lookup: impl FnOnce(AssetId, MediatorId) -> Result<AccountPublicKey, Error>`. `lookup` returns the asset's registered mediator key at the given position and is called only for a leg with a revealed asset-id. A proof whose kind does not match the leg returns `Error::InvalidProofType`.
- `MediatorAffirmationProof::verify_revealed` and `verify_revealed_with_context` are removed. Use `verify` and `verify_with_context`.

### Fee account registration binds `initial_rho`

A fee account's `initial_rho` is `Poseidon2(rho_randomness, ctx)` with `ctx = hash_to_field(FEE_RHO_CONTEXT_DST, compressed(pk) || asset_id || counter)`, where `hash_to_field` is [RFC 9380 Section 5.2](https://www.rfc-editor.org/rfc/rfc9380.html#section-5.2) with `expand_message_xmd` over SHA-256. The registration proof enforces this in a Bulletproofs R1CS proof over a vector commitment to `rho_randomness, initial_rho`. The Schnorr opening of that commitment shares its `initial_rho` response with the proof of the account commitment. The counter is public and in the transcript. A host can then neither register a fee account whose `initial_rho` is a power of another account's, nor copy the `initial_rho` of an account under another key. Previously the registration proof did not constrain how `initial_rho` was formed.

The fee account randomness derived from a master seed or secret key is `(randomness, rho_randomness)`, where it was `(initial_rho, initial_randomness)`. A fee account derived from the same seed or key gets a different `initial_rho` and `initial_randomness` than before.

Fee account registration proofs created before this change no longer verify. Their serialized form gains the counter, the vector commitment, its responses and the R1CS proof.

#### `polymesh-dart-bp`

- `fee_account::FeeAccountState::new` takes `counter` and `poseidon_config` and returns `(FeeAccountState, rho_randomness)`. `new_given_randomness` takes `counter, randomness, rho_randomness, poseidon_config` instead of `initial_rho, initial_randomness`.
- `fee_registration_account_commitment` takes `counter, randomness, rho_randomness, poseidon_config` instead of `initial_rho, initial_randomness`.
- `MasterSeed::derive_fee_account_randomness` returns `(randomness, rho_randomness)` instead of `(initial_rho, initial_randomness)`.
- `fee_account::RegTxnWithoutSkProof` is a struct with fields `resp_comm`, `comm_rho_bp`, `resp_comm_rho_bp` and `proof`.
- `RegTxnProofWithoutSkProtocol::init` takes `rho_randomness` and `counter` after `account_commitment`, and `pc_gens`, `bp_gens` and `poseidon_config` last, and returns `(protocol, Prover)`. `init_with_given_transcript` is replaced by `init_with_given_prover`. `gen_proof` takes `rng`, `challenge`, the `Prover` and `bp_gens`.
- `RegTxnWithoutSkProof::challenge_contribution` is replaced by `challenge_contribution_with_verifier` and `verify_with_given_transcript` by `verify_with_challenge`.
- `RegTxnProof::new` takes `rho_randomness` and `counter` after `account_commitment`, and `pc_gens`, `bp_gens` and `poseidon_config` after `account_comm_key`. `new_with_given_transcript` is removed.
- `RegTxnProof::verify` and `verify_split` take `rng` first, `counter` after `asset_id`, and `pc_gens`, `bp_gens` and `poseidon_config` before `rmc`. `verify_with_given_transcript` is replaced by `verify_and_return_tuples`. `verify_and_return_tuples` and the new `verify_split_and_return_tuples` return the R1CS `VerificationTuple`.
- The fee registration prover returns `RegistrationError` when `initial_rho` is not `fee_initial_rho(pk, asset_id, counter, rho_randomness)`. The regular registration prover returns `RegistrationError` when `rho` is not `Poseidon2(rho_randomness, asset_id || counter)`.
- New `fee_rho_context`, `fee_initial_rho`, `FEE_RHO_CONTEXT_DST` and transcript label `dst::FEE_REG_BP_RHO`.

#### `polymesh-dart`

- `FeeAccountState::new` and `FeeAccountAssetState::new` take `counter` and return `(state, rho_randomness)`. `new_given_randomness` takes `counter, randomness, rho_randomness` instead of `initial_rho, initial_randomness`.
- `AccountKeyPair::fee_account_state` returns `(FeeAccountAssetState, rho_randomness)`.
- `FeeAccountRegistrationProof` has a public `counter` field. `new` takes `counter` after `balance`. `new_given_state` takes `rho_randomness` and `counter` after `account_state`. `verify` takes `rng` after `identity`.
- `BatchedFeeAccountRegistrationProof::new` takes `(key, asset_id, balance, counter)` tuples. `verify` takes `rng` after `identity` and batch-verifies the R1CS proofs.
- `FeeRegHostProtocol::init` takes `rho_randomness` before `counter`. `finish` takes `rng` first.
- `FeeAccountRandomnessDeviceResponse` has fields `randomness` and `rho_randomness` instead of `initial_rho` and `initial_randomness`. `derive_fee_account_randomness` fills them.
- `create_fee_account_registration_auth_proof_given_randomness` takes `randomness, rho_randomness` instead of `initial_rho, initial_randomness`.
- `fee_account_state_from_pubkey_given_randomness` takes `counter` after `balance` and returns `(FeeAccountAssetState, rho_randomness)`.

### Trustee recovery of a registered account

The registration state of an account is recovered from the ciphertexts of its escrow alone, so a chain event can carry them without the rest of the proof.

#### `polymesh-dart-bp`

- New `EncryptionForRegistration::decrypt(encrypted_rho, encrypted_randomness, sk_T, enc_gen)` decrypts the escrowed `rho` and `randomness`, solving the discrete logs of all chunks in one batch. It returns `SolvingDiscreteLogFailed(index)` for a chunk with no discrete log in `[0, 2^CHUNK_BITS)`, where `index` runs over the chunks of `rho`, then of `randomness`.
- New `EncryptionForRegistration::recover_registration_state(encrypted_rho, encrypted_randomness, sk_T, enc_gen, pk_aff, pk_enc, asset_id, id, account_commitment, account_comm_key)` rebuilds the registration state from the decrypted escrow with a zero balance and counter. It returns `RegistrationCommitmentMismatch` when the state doesn't open `account_commitment`.
- `EncryptedScalar::decrypt` is removed. Use `EncryptionForRegistration::decrypt`.
- New error `RegistrationCommitmentMismatch`.
- New `discrete_log::solve_discrete_log_precomputed_batch_large`.

#### `polymesh-dart`

- New `EncryptedAccountState::recover_registration_state(sk_t, account, asset_id, identity, account_commitment)` returns the registration state of `account` from the escrow. It returns `EscrowChunkNotInRange(index)` for a chunk with no discrete log in `[0, 2^ACCOUNT_CHUNK_BITS)` and `EscrowCommitmentMismatch` when the state doesn't open `account_commitment`.
- New `AccountAssetRegistrationProof::recover_registration_state(sk_t, identity)` returns the registration state from the proof's escrow. It returns `NoTrusteeEscrow` when the proof has no escrow.
- New `EncryptedAccountStateBytes`, the SCALE-encodable form of `EncryptedAccountState`. `AccountAssetRegistrationProof::get_encrypted_state` returns it.
- `AccountAssetRegistrationProof::verify` returns `Result<Option<EncryptedAccountState>, Error>` instead of `Result<(), Error>`. The value is the proof's escrow, present when the asset has a force-transfer key in `asset_lookup`.
- `BatchedAccountAssetRegistrationProof::verify` and `batched_verify` return `Result<Vec<Option<EncryptedAccountState>>, Error>` instead of `Result<(), Error>`, with one escrow per proof in proof order.
- `EncryptedAccountState::decrypt` and `EncryptedScalar::decrypt` are removed. Use `EncryptedAccountState::recover_registration_state`.
- New errors `NoTrusteeEscrow`, `EscrowChunkNotInRange` and `EscrowCommitmentMismatch`.
