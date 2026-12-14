use bounded_collections::BoundedBTreeSet;
use codec::{Decode, DecodeWithMemTracking, Encode};
use scale_info::TypeInfo;

use super::{
    AccountTreeConfig, CurveTreeParameters, EncryptionPublicKey, EncryptionSecretKey, Error,
    dart_gens,
};
use crate::{BoundedCanonical, DartLimits, EncryptionKeyPair, PallasA, PallasScalar};
use ark_ec::AffineRepr;
use ark_std::vec::Vec;
use dock_crypto_utils::randomized_mult_checker::RandomizedMultCheckerGuard;
use polymesh_dart_bp::key_distribution;
use rand_core::{CryptoRng, RngCore};

pub const KEY_DIST_CHUNK_BITS: usize = 37;
pub const KEY_DIST_NUM_CHUNKS: usize = 7;

/// Wraps [`key_distribution::KeyDistributionProof`], proving that a secret key has been
/// correctly encrypted under each recipient's public key.
///
/// The proof owner distributes their encryption secret key to `recipient_pks`
/// so each recipient can independently decrypt it.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct KeyDistributionProof<T: DartLimits = ()> {
    /// The public key corresponding to the distributed secret key (`enc_key_gen * sk`).
    pub public_key: EncryptionPublicKey,
    /// The recipient public keys the secret was distributed to.
    pub recipient_pks: BoundedBTreeSet<EncryptionPublicKey, T::MaxKeyDistributionRecipients>,
    inner: BoundedCanonical<
        key_distribution::KeyDistributionProof<PallasA, KEY_DIST_CHUNK_BITS, KEY_DIST_NUM_CHUNKS>,
        T::MaxInnerProofSize,
    >,
}

impl<T: DartLimits> KeyDistributionProof<T> {
    /// Generate a key distribution proof proving that `enc_key` has been correctly
    /// split and encrypted for each entry in `recipient_pks`.
    ///
    /// `sk` is the key being distributed. `pk = enc_key_gen * sk`.
    pub fn new<R: RngCore + CryptoRng>(
        rng: &mut R,
        key: &EncryptionKeyPair,
        recipient_pks: Vec<EncryptionPublicKey>,
        nonce: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
    ) -> Result<Self, Error> {
        let sk = key.secret.clone();
        let pk_enc = key.public;
        let pk = pk_enc.get_affine()?;
        // Build the set first so that rec_pks uses BTreeSet iteration order, like Self::verify.
        // The better approach would be to pass as BtreeSet instead of Vec, but that breaks the API.
        let mut recipient_pks_set = BoundedBTreeSet::new();
        for rpk in recipient_pks {
            recipient_pks_set
                .try_insert(rpk)
                .map_err(|_| Error::TooManyPublicInputsInProof)?;
        }
        let rec_pks = recipient_pks_set
            .iter()
            .map(|k| k.get_affine())
            .collect::<Result<Vec<_>, _>>()?;

        let gens = dart_gens();
        let proof = key_distribution::KeyDistributionProof::new(
            rng,
            sk.inner().0,
            pk,
            &rec_pks,
            gens.enc_key_gen(),
            gens.leg_asset_value_gen(),
            nonce,
            tree_params.even_parameters.pc_gens(),
            tree_params.even_parameters.bp_gens(),
        )?;

        Ok(Self {
            public_key: pk_enc.clone(),
            recipient_pks: recipient_pks_set,
            inner: BoundedCanonical::wrap(&proof)?,
        })
    }

    pub fn verify<R: RngCore + CryptoRng>(
        &self,
        nonce: &[u8],
        tree_params: &CurveTreeParameters<AccountTreeConfig>,
        rng: &mut R,
    ) -> Result<(), Error> {
        let proof = self.inner.decode()?;
        let pk = self.public_key.get_affine()?;
        let rec_pks: Vec<PallasA> = self
            .recipient_pks
            .iter()
            .map(|k| k.get_affine())
            .collect::<Result<_, _>>()?;

        let gens = dart_gens();

        RandomizedMultCheckerGuard::new_using_rng(rng).with(|rmc| -> Result<(), Error> {
            proof.verify(
                rng,
                &pk,
                &rec_pks,
                gens.enc_key_gen(),
                gens.leg_asset_value_gen(),
                nonce,
                tree_params.even_parameters.pc_gens(),
                tree_params.even_parameters.bp_gens(),
                Some(rmc),
            )?;
            Ok(())
        })?;

        Ok(())
    }

    /// Decrypt the distributed secret key as the recipient at `recipient_index`.
    ///
    /// The caller provides their own `recipient_key` whose public key must match
    /// `self.recipient_pks[recipient_index]`.
    pub fn decrypt(
        &self,
        recipient_index: usize,
        recipient_key: &EncryptionSecretKey,
    ) -> Result<PallasScalar, Error> {
        let proof = self.inner.decode()?;
        let sk_enc = &recipient_key.inner().0;
        let enc_gen = dart_gens().leg_asset_value_gen().into_group();
        Ok(proof.decrypt(recipient_index, sk_enc, enc_gen)?)
    }

    /// Decrypt the distributed secret key with `recipient_key`, returning the distributed key
    /// pair. Errors with `NotAParty` when `recipient_key.public` is not among the recipients,
    /// and with `InconsistentKeyPair` when the decrypted secret does not match `public_key`.
    pub fn decrypt_for_recipient(
        &self,
        recipient_key: &EncryptionKeyPair,
    ) -> Result<EncryptionKeyPair, Error> {
        let recipient_index = self
            .recipient_pks
            .iter()
            .position(|pk| pk == &recipient_key.public)
            .ok_or(Error::NotAParty)?;
        let sk = self.decrypt(recipient_index, &recipient_key.secret)?;
        let pair = EncryptionKeyPair {
            public: self.public_key.clone(),
            secret: EncryptionSecretKey(polymesh_dart_bp::keys::DecKey(sk)),
        };
        pair.check_consistency()?;
        Ok(pair)
    }
}
