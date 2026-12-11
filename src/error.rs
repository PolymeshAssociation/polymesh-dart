use thiserror::Error;

use polymesh_dart_common::{AssetId, Balance, LegId, MediatorId};

use crate::{ChildIndex, LeafIndex, NodeIndex, NodeLevel};
use ark_std::{format, string::String};
use dock_crypto_utils::error::UtilsError;

/// The errors that can occur in the Dart protocol.
#[derive(Debug, Error)]
#[non_exhaustive]
pub enum Error {
    /// DART Bulletproofs error.
    #[error("DART Bulletproofs error: {0}")]
    DartBulletproofsError(#[from] polymesh_dart_bp::Error),

    /// Proof generation error.
    #[error("Proof generation error: {0}")]
    ProofGenerationError(String),

    /// Curve tree error.
    #[cfg(feature = "host_proofs")]
    #[error("Curve tree error: {0:?}")]
    CurveTreeError(#[from] curve_tree_relations::error::Error),

    /// Leaf not found in the curve tree.
    #[error("Leaf not found in the curve tree")]
    LeafNotFound,

    /// Leaf index not found in the curve tree.
    #[error("Leaf index not found in the curve tree: {0}")]
    LeafIndexNotFound(LeafIndex),

    /// Account/Encryption public key already exists.
    #[error("Account/Encryption public key already exists.")]
    AccountPublicKeyExists,

    /// Bounded container size limit exceeded.
    #[error("Bounded container size limit exceeded.")]
    BoundedContainerSizeLimitExceeded,

    /// Bulletproof r1cs error.
    #[cfg(feature = "host_proofs")]
    #[error("Bulletproof r1cs error: {0:?}")]
    BulletproofR1CSError(#[from] bulletproofs::errors::R1CSError),

    /// Curve tree root not found.
    #[error("Curve tree root not found.")]
    CurveTreeRootNotFound,

    /// Curve tree leaf index is out of bounds.
    #[error("Curve tree leaf index is out of bounds: {0}")]
    CurveTreeLeafIndexOutOfBounds(LeafIndex),

    /// Curve tree invalid child index.
    #[error("Curve tree invalid child index: {0}")]
    CurveTreeInvalidChildIndex(ChildIndex),

    /// Curve tree leaf cannot have children.
    #[error("Curve tree leaf cannot have children.")]
    CurveTreeLeafCannotHaveChildren,

    /// Curve tree invalid child node.
    #[error("Curve tree invalid child node at level {level}, index {index}")]
    CurveTreeInvalidChildNode { level: NodeLevel, index: NodeIndex },

    /// Curve tree node not found at a specific level and index.
    #[error("Curve tree node not found at level {level}, index {index}")]
    CurveTreeNodeNotFound { level: NodeLevel, index: NodeIndex },

    /// Curve tree generator not found.
    #[error("Curve tree generator not found.")]
    CurveTreeGeneratorNotFound,

    /// Curve tree cannot update a leaf in an append-only tree.
    #[error("Curve tree cannot update a leaf in an append-only tree.")]
    CurveTreeCannotUpdateLeafInAppendOnlyTree,

    /// Asset not found.
    #[error("Asset not found: {0:?}")]
    AssetNotFound(AssetId),

    /// Mediator not found.
    #[error("Mediator not found: {0}")]
    MediatorNotFound(MediatorId),

    /// Arkworks serialization error.
    #[error("Arkworks serialization error: {0}")]
    ArkworksSerializationError(ark_serialize::SerializationError),

    /// Curve tree block number not found.
    #[error("Curve tree block number not found.")]
    CurveTreeBlockNumberNotFound,

    /// Curve tree backend is read-only.
    #[error("Curve tree backend is read-only.")]
    CurveTreeBackendReadOnly,

    /// Curve tree update error.
    #[error("Curve tree update error.")]
    CurveTreeUpdateError,

    /// Leg decryption error.
    #[error("Leg decryption error: {0}")]
    LegDecryptionError(String),

    /// The registration proof escrows no `rho` and `randomness` to a trustee key.
    #[error("The registration proof has no trustee escrow")]
    NoTrusteeEscrow,

    /// An escrowed chunk has no discrete log in `[0, 2^ACCOUNT_CHUNK_BITS)`.
    #[error("Escrowed chunk {0} has no discrete log in range")]
    EscrowChunkNotInRange(usize),

    /// The state rebuilt from the decrypted escrow and the identity doesn't open the registration
    /// commitment.
    #[error("The recovered state doesn't open the registration commitment")]
    EscrowCommitmentMismatch,

    /// The key pair's secret key is zero, its public key is not a valid point, or the secret key
    /// does not match the public key.
    #[error("Inconsistent {key} key pair: {reason}")]
    InconsistentKeyPair {
        key: KeyPairKind,
        reason: KeyPairInconsistency,
    },

    /// The encryption key is not an auditor/mediator key of the leg.
    #[error("Key is not a party to the leg")]
    NotAParty,

    /// The encryption key is a party to the leg but the amount is above `max_amount`.
    #[error("Leg amount is above the bound {0}")]
    AmountExceedsBound(Balance),

    /// The asset-id is revealed and no key index decrypts the amount within `max_amount`, so the
    /// key is either not a party or the amount is above the bound.
    #[error("Key is not a party to the leg or the leg amount is above the bound {0}")]
    NotAPartyOrAmountExceedsBound(Balance),

    /// The encryption key is a mediator key of the leg but the asset-id is above `max_asset_id`.
    #[error("Leg asset-id is above the bound {0}")]
    AssetIdExceedsBound(AssetId),

    /// Hex decode error.
    #[error("Hex decode error")]
    HexDecodeError,

    /// Scale decode error.
    #[error("Scale decode error")]
    DecodeError,

    /// Too many public inputs in proof.
    #[error("Too many public inputs in proof")]
    TooManyPublicInputsInProof,

    /// Bounded Canonical value exceeds the specified bound.
    #[error("Bounded Canonical value exceeds the specified bound")]
    ValueExceedsBound,

    /// Too many account asset registration proofs in transaction.
    #[error("Too many account asset registration proofs in transaction")]
    TooManyAccountAssetRegProofs,

    /// Encryption key missing for mediator.
    #[error("Encryption key missing for mediator")]
    EncryptionKeyMissing,

    /// Too many proofs in batched proof.
    #[error("Too many proofs in batched proof")]
    TooManyBatchedProofs,

    /// Too many keys in a leg.
    #[error("Too many keys in a leg")]
    TooManyKeys,

    /// RMC failed to verify.
    #[error("RMC failed to verify")]
    RMCVerifyError,

    /// Error during crypto operation.
    #[error("Error during crypto operation: {0}")]
    CryptoError(String),

    /// The proof doesn't match the leg's asset-id kind.
    #[error("The proof doesn't match the leg's asset-id kind")]
    InvalidProofType,

    /// Device protocol error.
    #[error("Device error: {0}")]
    Device(String),

    /// Unsupported number of legs
    #[error("Unsupported number of legs: {0}")]
    UnsupportedNumberOfLegs(usize),

    /// The settlement has a different number of legs than the affirmations given for it.
    #[error("Settlement has {expected} legs but {actual} are given")]
    LegCountMismatch { expected: usize, actual: usize },

    /// No affirmations are added yet for the leg.
    #[error("Leg {0} is not added yet")]
    LegNotAdded(LegId),

    /// The affirmation proof is for a different leg.
    #[error("Affirmation is not for leg {0}")]
    AffirmationLegMismatch(LegId),

    /// The mediator affirmation rejects the leg.
    #[error("Mediator {mediator} rejects leg {leg_id}")]
    MediatorRejected { leg_id: LegId, mediator: MediatorId },

    /// The leg already has an affirmation from the mediator.
    #[error("Leg {leg_id} already has an affirmation from mediator {mediator}")]
    DuplicateMediatorAffirmation { leg_id: LegId, mediator: MediatorId },

    /// The leg has a different number of mediators than the affirmations given for it.
    #[error("Leg {leg_id} has {expected} mediators but {actual} affirmations are given")]
    MediatorCountMismatch {
        leg_id: LegId,
        expected: usize,
        actual: usize,
    },
}

impl From<UtilsError> for Error {
    fn from(err: UtilsError) -> Self {
        match err {
            UtilsError::MultCheckFailed => Error::RMCVerifyError,
            other => Error::CryptoError(format!("Crypto operation error: {other}")),
        }
    }
}

impl From<ark_serialize::SerializationError> for Error {
    fn from(err: ark_serialize::SerializationError) -> Self {
        Error::ArkworksSerializationError(err)
    }
}

/// The key pair checked by `check_consistency`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyPairKind {
    Encryption,
    Account,
}

impl core::fmt::Display for KeyPairKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Encryption => "encryption",
            Self::Account => "account",
        })
    }
}

/// Why `check_consistency` rejected a key pair.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum KeyPairInconsistency {
    ZeroSecret,
    InvalidPublicKey,
    Mismatch,
}

impl core::fmt::Display for KeyPairInconsistency {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroSecret => "secret key is zero",
            Self::InvalidPublicKey => "public key is not a valid point",
            Self::Mismatch => "secret key does not match public key",
        })
    }
}
