# Changelog

## 1.1.0

### Breaking changes

`polymesh-dart`:

- `Error` is `#[non_exhaustive]`.
- `LegEncrypted::try_decrypt_with_key` reports failures as `NotAParty`, `AmountExceedsBound`, `NotAPartyOrAmountExceedsBound` or `AssetIdExceedsBound` instead of `LegDecryptionError`.
- `InstantSettlementProof::check_leg_references` also rejects a leg with two affirmations from the same mediator key index.
- Device registration (W2/W3 split):
  - `create_registration_auth_proof` takes the device's `seed`, `path` and `counter_s` and derives the registration randomness. `create_registration_auth_proof_given_randomness` takes the randomness.
  - `RegistrationDeviceRequest` has a `counter` field. The fee account registration request replaces `account_commitment`, `initial_rho` and `initial_randomness` with `counter`.
  - `Device::with_keys` is removed.

`polymesh-dart-bp`:

- `Error` is `#[non_exhaustive]`.
- Leg decryption reports `AmountNotInRange`, `AssetIdNotInRange` or `MissingAssetIdEphemeralKey` instead of `DecryptionFailed`.
- `ensure_valid_fee_registration_opening` is removed. Fee account registration proofs bind the account commitment with `new_with_account_commitment` / `verify_with_account_commitment`.
- `test_params_for_poseidon2` returns `&'static Poseidon2Params<Fr>`.

### Deprecated

- `LegEncrypted::try_decrypt`, `decrypt` and `decrypt_decoded`. Use `try_decrypt_partial`, `decrypt_partial` and `decrypt_decoded_partial`, and `Leg::try_from` on the `DecryptedLeg` where both keys are needed.

### Fixed

- A proof constructor that errors restores `pending_state` to its value before the call: the affirmation, mint, fee topup and fee payment proofs, `BatchedFeeAccountTopupProof::new`, and the `init` of the host split protocols. It used to leave the state of the failed proof pending. A failed device step or `finish` of a host split protocol still leaves it set, since `finish` does not take the account state and the protocols have no abort method.

### Added

- `InstantSettlementProofBuilder` to bundle a `SettlementProof` with each leg's sender, receiver and mediator affirmations, with errors `LegCountMismatch`, `LegNotAdded`, `AffirmationLegMismatch`, `MediatorRejected`, `DuplicateMediatorAffirmation` and `MediatorCountMismatch`.
- `InstantSettlementProof::verify_with_context` verifies the settlement proof and every leg affirmation, reporting the same errors as the builder.
- `AccountAssetState::rollback_pending_state_on_error` and `FeeAccountAssetState::rollback_pending_state_on_error` run a closure and restore `pending_state` if it errors. Callers of the host split protocols can wrap `init`, the device step and `finish` with it when the device step is synchronous, or otherwise save `pending_state` before `init` and restore it on failure.
- `check_consistency` on key pairs, failing with `InconsistentKeyPair { key, reason }`.
- `LegEncrypted::find_mediator`.
- `LegEncrypted::try_decrypt_partial`, `decrypt_partial` and `decrypt_decoded_partial` return a `DecryptedLeg`, whose `sender` and `receiver` are `Option`s. The counterparty's key is `None` when the leg hides it from the decrypting sender or receiver, where `try_decrypt` returns `None` and `decrypt` errors. `try_decrypt_partial` returns `Result<Option<(DecryptedLeg, LegRole)>, Error>`. `Ok(None)` means the keys are neither the sender nor the receiver. Errors when the leg or the keys cannot be decoded, or when the leg fails to decrypt for the identified role.
- `TryFrom<DecryptedLeg> for Leg`, which errors with `LegDecryptionError` when the sender or receiver key is `None`.
- `non_relayer_batch_proof_context`, `BATCHED_PROOFS_CTX` and `INSTANT_SETTLEMENT_CTX`.
- `AccountStateUpdateAction` and `FeeAccountStateUpdateAction`.
