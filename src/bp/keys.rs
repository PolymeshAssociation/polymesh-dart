#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

use codec::{Decode, DecodeWithMemTracking, Encode, MaxEncodedLen};
use scale_info::TypeInfo;

use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{Zero, string::String, vec::Vec};

use bounded_collections::BoundedVec;
use rand_core::{CryptoRng, RngCore};
use zeroize::{Zeroize, ZeroizeOnDrop};

use polymesh_dart_bp::auth_proofs::keys::{
    ACCOUNT_RANDOMNESS_DST, FEE_ACCOUNT_RANDOMNESS_DST, MIN_IKM_LEN, extend_with_len, hkdf_to_field,
};
use polymesh_dart_bp::{account_registration::MasterSeed as BPMasterSeed, keys as bp_keys};
use polymesh_dart_common::NullifierSkGenCounter;

use super::encode::*;
use super::*;
use crate::*;

/// The encryption public key, which can be shared freely.
#[derive(
    Copy,
    Clone,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    Default,
    TypeInfo,
    Debug,
    PartialEq,
    Eq,
    Hash,
    PartialOrd,
    Ord,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "utoipa", schema(value_type = String, format = Binary, examples("0xceae8587b3e968b9669df8eb715f73bcf3f7a9cd3c61c515a4d80f2ca59c8114")))]
pub struct EncryptionPublicKey(CompressedAffine);

/// FromStr for EncryptionPublicKey
impl core::str::FromStr for EncryptionPublicKey {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Self(CompressedAffine::from_str(s)?))
    }
}

impl EncryptionPublicKey {
    /// Creates a `EncryptionPublicKey` from a hex string.
    pub fn from_str(s: &str) -> Result<Self, Error> {
        Ok(Self(CompressedAffine::from_str(s)?))
    }

    /// Converts a `AccountPublicKey` to a hex string.
    pub fn to_string(&self) -> String {
        self.0.to_string()
    }

    /// Creates a `EncryptionPublicKey` from an affine point.
    pub fn from_affine(affine: PallasA) -> Result<Self, Error> {
        Ok(Self(CompressedAffine::try_from(affine)?))
    }

    /// Gets the affine point corresponding to the `EncryptionPublicKey`.
    pub fn get_affine(&self) -> Result<PallasA, Error> {
        Ok(PallasA::try_from(&self.0)?)
    }

    /// Creates an `EncryptionPublicKey` from a BP encryption key.
    pub fn from_bp_key(pk: bp_keys::EncKey<PallasA>) -> Result<Self, Error> {
        Self::from_affine(pk.0)
    }

    /// Gets the BP encryption key corresponding to the `EncryptionPublicKey`.
    pub fn get_bp_key(&self) -> Result<bp_keys::EncKey<PallasA>, Error> {
        Ok(bp_keys::EncKey(self.get_affine()?))
    }
}

/// The encryption secret key, which should be kept private.
#[derive(
    Clone,
    Debug,
    Default,
    CanonicalSerialize,
    CanonicalDeserialize,
    PartialEq,
    Eq,
    Zeroize,
    ZeroizeOnDrop,
)]
pub struct EncryptionSecretKey(pub(crate) bp_keys::DecKey<PallasA>);

impl EncryptionSecretKey {
    /// Gets the inner decryption key.
    pub fn inner(&self) -> &bp_keys::DecKey<PallasA> {
        &self.0
    }
}

/// The encryption key pair, consisting of the public and secret keys.
#[derive(
    Clone, Debug, Encode, Decode, DecodeWithMemTracking, PartialEq, Eq, Zeroize, ZeroizeOnDrop,
)]
pub struct EncryptionKeyPair {
    #[zeroize(skip)]
    pub public: EncryptionPublicKey,
    pub secret: EncryptionSecretKey,
}

impl EncryptionKeyPair {
    /// Generates a new set of encryption keys using the provided RNG.
    pub fn rand<R: RngCore + CryptoRng>(rng: &mut R) -> Result<Self, Error> {
        let (enc, enc_pk) = bp_keys::keygen_enc(rng, dart_gens().enc_key_gen());
        Ok(Self {
            public: EncryptionPublicKey::from_bp_key(enc_pk)?,
            secret: EncryptionSecretKey(enc),
        })
    }

    /// Checks that the secret key is non-zero, the public key is a valid point and the public key
    /// equals `enc_key_gen * sk` for the `enc_key_gen` generator of `dart_gens()`.
    pub fn check_consistency(&self) -> Result<(), Error> {
        let inconsistent = |reason| Error::InconsistentKeyPair {
            key: KeyPairKind::Encryption,
            reason,
        };
        let sk = &self.secret.0.0;
        if sk.is_zero() {
            return Err(inconsistent(KeyPairInconsistency::ZeroSecret));
        }
        let pk = self
            .public
            .get_affine()
            .map_err(|_| inconsistent(KeyPairInconsistency::InvalidPublicKey))?;
        if pk != (dart_gens().enc_key_gen() * sk).into_affine() {
            return Err(inconsistent(KeyPairInconsistency::Mismatch));
        }
        Ok(())
    }
}

/// The account public key, which can be shared freely.
#[derive(
    Copy,
    Clone,
    MaxEncodedLen,
    Encode,
    Decode,
    DecodeWithMemTracking,
    Default,
    TypeInfo,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[cfg_attr(feature = "utoipa", schema(value_type = String, format = Binary, examples("0xceae8587b3e968b9669df8eb715f73bcf3f7a9cd3c61c515a4d80f2ca59c8114")))]
pub struct AccountPublicKey(pub(crate) CompressedAffine);

/// FromStr for AccountPublicKey
impl core::str::FromStr for AccountPublicKey {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Self(CompressedAffine::from_str(s)?))
    }
}

impl AccountPublicKey {
    /// Creates a `AccountPublicKey` from a hex string.
    pub fn from_str(s: &str) -> Result<Self, Error> {
        Ok(Self(CompressedAffine::from_str(s)?))
    }

    /// Converts a `AccountPublicKey` to a hex string.
    pub fn to_string(&self) -> String {
        self.0.to_string()
    }

    /// Creates a `AccountPublicKey` from an affine point.
    pub fn from_affine(affine: PallasA) -> Result<Self, Error> {
        Ok(Self(CompressedAffine::try_from(affine)?))
    }

    /// Gets the affine point corresponding to the `AccountPublicKey`.
    pub fn get_affine(&self) -> Result<PallasA, Error> {
        Ok(PallasA::try_from(&self.0)?)
    }

    /// Creates an `AccountPublicKey` from a BP verification key.
    pub fn from_bp_key(pk: bp_keys::VerKey<PallasA>) -> Result<Self, Error> {
        Self::from_affine(pk.0)
    }

    /// Gets the BP verification key corresponding to the `AccountPublicKey`.
    pub fn get_bp_key(&self) -> Result<bp_keys::VerKey<PallasA>, Error> {
        Ok(bp_keys::VerKey(self.get_affine()?))
    }
}

/// The account secret key, which should be kept private.
#[derive(
    Clone,
    Debug,
    Default,
    CanonicalSerialize,
    CanonicalDeserialize,
    PartialEq,
    Eq,
    Zeroize,
    ZeroizeOnDrop,
)]
pub struct AccountSecretKey(pub(crate) bp_keys::SigKey<PallasA>);

/// The account key pair, consisting of the public and secret keys.
#[derive(
    Clone, Debug, Encode, Decode, DecodeWithMemTracking, PartialEq, Eq, Zeroize, ZeroizeOnDrop,
)]
pub struct AccountKeyPair {
    #[zeroize(skip)]
    pub public: AccountPublicKey,
    pub secret: AccountSecretKey,
}

impl AccountKeyPair {
    /// Generates a new set of account keys using the provided RNG.
    pub fn rand<R: RngCore + CryptoRng>(rng: &mut R) -> Result<Self, Error> {
        let (account, account_pk) = bp_keys::keygen_sig(rng, dart_gens().sig_key_gen());
        Ok(Self {
            public: AccountPublicKey::from_bp_key(account_pk)?,
            secret: AccountSecretKey(account),
        })
    }

    /// Checks that the secret key is non-zero, the public key is a valid point and the public key
    /// equals `sig_key_gen * sk` for the `sig_key_gen` generator of `dart_gens()`.
    pub fn check_consistency(&self) -> Result<(), Error> {
        let inconsistent = |reason| Error::InconsistentKeyPair {
            key: KeyPairKind::Account,
            reason,
        };
        let sk = &self.secret.0.0;
        if sk.is_zero() {
            return Err(inconsistent(KeyPairInconsistency::ZeroSecret));
        }
        let pk = self
            .public
            .get_affine()
            .map_err(|_| inconsistent(KeyPairInconsistency::InvalidPublicKey))?;
        if pk != (dart_gens().sig_key_gen() * sk).into_affine() {
            return Err(inconsistent(KeyPairInconsistency::Mismatch));
        }
        Ok(())
    }

    /// Derives commitment randomness from the account secret key, identity, asset ID, and counter.
    /// Differs from `MasterSeed::derive_account_randomness` for the same keys. An account opened
    /// with this is recoverable only from its secret key and identity.
    pub fn derive_account_randomness(
        &self,
        identity: &[u8],
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
    ) -> Result<(PallasScalar, PallasScalar), Error> {
        self.derive_randomness(ACCOUNT_RANDOMNESS_DST, identity, asset_id, counter)
    }

    /// Derives fee account `(randomness, rho_randomness)` from the same input as
    /// `derive_account_randomness` under a separate domain. Differs from
    /// `MasterSeed::derive_fee_account_randomness` for the same keys.
    pub fn derive_fee_account_randomness(
        &self,
        identity: &[u8],
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
    ) -> Result<(PallasScalar, PallasScalar), Error> {
        self.derive_randomness(FEE_ACCOUNT_RANDOMNESS_DST, identity, asset_id, counter)
    }

    /// Creates a fee account state from `derive_fee_account_randomness`. Returns
    /// `(FeeAccountAssetState, rho_randomness)` where `rho_randomness` is needed for the registration proof.
    pub fn fee_account_state(
        &self,
        asset_id: AssetId,
        balance: Balance,
        counter: NullifierSkGenCounter,
        identity: &[u8],
    ) -> Result<(FeeAccountAssetState, PallasScalar), Error> {
        let (randomness, rho_randomness) =
            self.derive_fee_account_randomness(identity, asset_id, counter)?;
        let state = FeeAccountAssetState::new_given_randomness(
            &self.public,
            asset_id,
            balance,
            counter,
            randomness,
            rho_randomness,
        )?;
        Ok((state, rho_randomness))
    }

    fn derive_randomness(
        &self,
        dst: &[u8],
        identity: &[u8],
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
    ) -> Result<(PallasScalar, PallasScalar), Error> {
        // For creating randomness, use key `secret_key` and info `len(identity) || identity || asset_id || counter_n`
        let mut secret_key = self.secret.encode();
        let mut info = Vec::new();
        extend_with_len(&mut info, identity);
        info.extend(asset_id.to_le_bytes());
        info.extend(counter.to_le_bytes());
        // Need two independent field elements, `randomness`, `rho_randomness`
        let elems = hkdf_to_field::<PallasScalar, 2>(dst, &secret_key, &info);
        secret_key.zeroize();
        let [randomness, rho_randomness] = elems?;
        Ok((randomness, rho_randomness))
    }

    /// Creates an account state for the given asset, counter, and identity.
    pub fn account_state(
        &self,
        enc_key: &EncryptionPublicKey,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        identity: &[u8],
    ) -> Result<(AccountState, PallasScalar), Error> {
        let params = poseidon_params();
        let (randomness, rho_randomness) =
            self.derive_account_randomness(identity, asset_id, counter)?;
        let id = hash_identity::<PallasScalar>(identity);
        let state = BPAccountState::new_given_randomness(
            id,
            self.public.get_affine()?,
            enc_key.get_affine()?,
            asset_id,
            counter,
            randomness,
            rho_randomness,
            &params.params,
        )?;
        Ok((state.try_into()?, rho_randomness))
    }
}

/// The pair of public keys for an account: the encryption public key and the account public key.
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
    PartialOrd,
    Ord,
    Hash,
)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct AccountPublicKeys {
    pub enc: EncryptionPublicKey,
    pub acct: AccountPublicKey,
}

/// MasterSeed for generating account keys
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct MasterSeed(BPMasterSeed);

impl MasterSeed {
    /// From a `0x`- or `0X`-prefixed hex string, or else the string's raw bytes. Not a BIP-39 mnemonic.
    /// Rejects a seed shorter than `MIN_IKM_LEN` bytes.
    pub fn from_seed(seed: &str) -> Result<Self, Error> {
        // If the seed is a hex string, use it directly; otherwise, use its raw bytes.
        let seed_bytes = match seed.strip_prefix("0x").or_else(|| seed.strip_prefix("0X")) {
            Some(hex_seed) => hex::decode(hex_seed).map_err(|_| Error::HexDecodeError)?,
            None => seed.as_bytes().to_vec(),
        };
        if seed_bytes.len() < MIN_IKM_LEN {
            return Err(
                polymesh_dart_bp::Error::SeedTooShort(seed_bytes.len(), MIN_IKM_LEN).into(),
            );
        }
        Ok(Self(BPMasterSeed::new(seed_bytes)))
    }

    /// Derives account keys from the master seed, path and index.
    pub fn derive_account_keys(&self, path: &str) -> Result<AccountKeys, Error> {
        let enc_key_gen = dart_gens().enc_key_gen();
        let sig_key_gen = dart_gens().sig_key_gen();
        let ((acct_sk, acct_pk), (enc_sk, enc_pk)) =
            self.0
                .derive_keys(path.as_bytes(), 0, sig_key_gen, enc_key_gen)?;
        Ok(AccountKeys {
            enc: EncryptionKeyPair {
                public: EncryptionPublicKey::from_affine(enc_pk.0)?,
                secret: EncryptionSecretKey(enc_sk),
            },
            acct: AccountKeyPair {
                public: AccountPublicKey::from_affine(acct_pk.0)?,
                secret: AccountSecretKey(acct_sk),
            },
        })
    }
}

/// The pair of key pairs for an account: the encryption key pair and the account key pair.
#[derive(
    Clone, Debug, Encode, Decode, DecodeWithMemTracking, PartialEq, Eq, Zeroize, ZeroizeOnDrop,
)]
pub struct AccountKeys {
    pub enc: EncryptionKeyPair,
    pub acct: AccountKeyPair,
}

impl AccountKeys {
    /// Generates a new set of account keys using the provided RNG.
    pub fn rand<R: RngCore + CryptoRng>(rng: &mut R) -> Result<Self, Error> {
        let enc = EncryptionKeyPair::rand(rng)?;
        let acct = AccountKeyPair::rand(rng)?;
        Ok(Self { enc, acct })
    }

    /// Generates a new set of account keys using the provided string as a seed.
    pub fn from_seed(seed: &str) -> Result<Self, Error> {
        let mut rng = rng_from_seed_str(seed);
        Self::rand(&mut rng)
    }

    /// Initializes a new asset state for the account.
    pub fn init_asset_state(
        &self,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        identity: &[u8],
    ) -> Result<(AccountAssetState, PallasScalar), Error> {
        AccountAssetState::new(self, asset_id, counter, identity)
    }

    /// Creates an account state for the given asset, counter, and identity.
    pub fn account_state(
        &self,
        asset_id: AssetId,
        counter: NullifierSkGenCounter,
        identity: &[u8],
    ) -> Result<(AccountState, PallasScalar), Error> {
        self.acct
            .account_state(&self.enc.public, asset_id, counter, identity)
    }

    /// Returns the public keys for the account.
    pub fn public_keys(&self) -> AccountPublicKeys {
        AccountPublicKeys {
            enc: self.enc.public,
            acct: self.acct.public,
        }
    }

    /// Checks the encryption key pair, then the account key pair, with
    /// [`EncryptionKeyPair::check_consistency`] and [`AccountKeyPair::check_consistency`].
    pub fn check_consistency(&self) -> Result<(), Error> {
        self.enc.check_consistency()?;
        self.acct.check_consistency()
    }
}

/// DART account registration proof.
///
/// This is used to prove knowledge of the secret keys (account and encryption keys) for 1 or more DART accounts.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct AccountRegistrationProof<T: DartLimits = ()> {
    pub accounts: BoundedVec<AccountPublicKeys, T::MaxKeysPerRegProof>,

    inner: BoundedCanonical<bp_keys::InvestorKeyRegProof<PallasA>, T::MaxInnerProofSize>,
}

impl<T: DartLimits> AccountRegistrationProof<T> {
    /// Generate a new account registration proof for the given accounts.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        accounts: &[AccountKeys],
        identity: &[u8],
    ) -> Result<Self, Error> {
        let mut bounded_accounts = BoundedVec::with_bounded_capacity(accounts.len());
        let mut keys = Vec::with_capacity(accounts.len());

        for account in accounts {
            bounded_accounts
                .try_push(account.public_keys())
                .map_err(|_| Error::TooManyPublicInputsInProof)?;

            let acc_pub = account.acct.public.get_affine()?;
            let acc_sec = account.acct.secret.0.0;
            let enc_pub = account.enc.public.get_affine()?;
            let enc_sec = account.enc.secret.0.0;
            keys.push(((acc_pub, acc_sec), (enc_pub, enc_sec)));
        }

        let proof = bp_keys::InvestorKeyRegProof::new(
            rng,
            keys,
            identity,
            dart_gens().sig_key_gen(),
            dart_gens().enc_key_gen(),
        )?;

        Ok(Self {
            accounts: bounded_accounts,
            inner: BoundedCanonical::wrap(&proof)?,
        })
    }

    /// Assemble the proof from a device response. The host holds no secret key.
    /// Carries the same public keys as [`Self::new`].
    pub fn assemble(
        response: super::key_reg_split::KeyRegistrationDeviceResponse,
    ) -> Result<Self, Error> {
        let mut bounded_accounts = BoundedVec::with_bounded_capacity(response.accounts.len());
        for (acct, enc) in &response.accounts {
            bounded_accounts
                .try_push(AccountPublicKeys {
                    acct: AccountPublicKey(*acct),
                    enc: EncryptionPublicKey(*enc),
                })
                .map_err(|_| Error::TooManyPublicInputsInProof)?;
        }
        let proof = response.inner.decode()?;
        Ok(Self {
            accounts: bounded_accounts,
            inner: BoundedCanonical::wrap(&proof)?,
        })
    }

    /// Verify the account registration proof.
    pub fn verify(&self, identity: &[u8]) -> Result<(), Error> {
        let proof = self.inner.decode()?;
        let pk_refs: Vec<_> = self
            .accounts
            .iter()
            .map(|keys| -> Result<_, Error> {
                Ok((keys.acct.get_affine()?, keys.enc.get_affine()?))
            })
            .collect::<Result<_, _>>()?;
        proof.verify(
            pk_refs,
            identity,
            dart_gens().sig_key_gen(),
            dart_gens().enc_key_gen(),
        )?;
        Ok(())
    }

    /// Get the number of accounts in the proof.
    pub fn len(&self) -> usize {
        self.accounts.len()
    }
}

/// Encryption key registration proof for auditors and mediators.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct EncryptionKeyRegistrationProof<T: DartLimits = ()> {
    pub keys: BoundedVec<EncryptionPublicKey, T::MaxKeysPerRegProof>,

    inner: BoundedCanonical<bp_keys::AudMedRegProof<PallasA>, T::MaxInnerProofSize>,
}

impl<T: DartLimits> EncryptionKeyRegistrationProof<T> {
    /// Generate a new encryption key registration proof for the given keys.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        keys: &[EncryptionKeyPair],
        identity: &[u8],
    ) -> Result<Self, Error> {
        let mut bounded_keys = BoundedVec::with_bounded_capacity(keys.len());
        let mut key_pairs = Vec::with_capacity(keys.len());

        for key in keys {
            bounded_keys
                .try_push(key.public)
                .map_err(|_| Error::TooManyPublicInputsInProof)?;
            let pub_key = key.public.get_affine()?;
            let sec_key = key.secret.0.0;
            key_pairs.push((pub_key, sec_key));
        }

        let proof =
            bp_keys::AudMedRegProof::new(rng, key_pairs, identity, dart_gens().enc_key_gen())?;

        Ok(Self {
            keys: bounded_keys,
            inner: BoundedCanonical::wrap(&proof)?,
        })
    }

    /// Assemble the proof from a device response. The host holds no secret key.
    /// Carries the same public keys as [`Self::new`].
    pub fn assemble(
        response: key_reg_split::EncryptionKeyRegistrationDeviceResponse,
    ) -> Result<Self, Error> {
        let mut bounded_keys = BoundedVec::with_bounded_capacity(response.keys.len());
        for enc in &response.keys {
            bounded_keys
                .try_push(EncryptionPublicKey(*enc))
                .map_err(|_| Error::TooManyPublicInputsInProof)?;
        }
        let proof = response.inner.decode()?;
        Ok(Self {
            keys: bounded_keys,
            inner: BoundedCanonical::wrap(&proof)?,
        })
    }

    /// Verify the encryption key registration proof.
    pub fn verify(&self, identity: &[u8]) -> Result<(), Error> {
        let proof = self.inner.decode()?;
        let pk_refs: Vec<_> = self
            .keys
            .iter()
            .map(|key| -> Result<_, Error> { Ok(key.get_affine()?) })
            .collect::<Result<_, _>>()?;
        proof.verify(pk_refs, identity, dart_gens().enc_key_gen())?;
        Ok(())
    }

    /// Get the number of keys in the proof.
    pub fn len(&self) -> usize {
        self.keys.len()
    }
}
