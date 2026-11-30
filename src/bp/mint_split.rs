use bulletproofs::r1cs::ConstraintSystem;
use rand_core::{CryptoRng, RngCore};

use dock_crypto_utils::transcript::{MerlinTranscript, Transcript};
use polymesh_dart_bp::TXN_CHALLENGE_LABEL;
use polymesh_dart_bp::account::mint::{MintTxnProof, MintTxnProofPartialProtocol};
use polymesh_dart_bp::util::{
    BPProof, append_auth_proof_and_get_challenge, prove_with_rng, serialize_challenge,
};

use super::encode::*;
use super::split_types::*;
use super::*;
use crate::*;

type BPMintTxnProof = MintTxnProof<
    ACCOUNT_TREE_L,
    <PallasParameters as CurveConfig>::ScalarField,
    <VestaParameters as CurveConfig>::ScalarField,
    PallasParameters,
    VestaParameters,
>;

type BPMintTxnProofPartialProtocol = MintTxnProofPartialProtocol<
    <PallasParameters as CurveConfig>::ScalarField,
    <VestaParameters as CurveConfig>::ScalarField,
    PallasParameters,
    VestaParameters,
    ACCOUNT_TREE_L,
>;

// Mint — W3 split

pub struct MintHostProtocol<C: CurveTreeConfig = AccountTreeConfig> {
    protocol: BPMintTxnProofPartialProtocol,
    even_prover: bulletproofs::r1cs::Prover<'static, MerlinTranscript, PallasA>,
    odd_prover: bulletproofs::r1cs::Prover<'static, MerlinTranscript, VestaA>,
    nullifier: PallasA,
    updated_commitment: AccountStateCommitment,
    pk: AccountPublicKey,
    pk_enc: EncryptionPublicKey,
    asset_id: AssetId,
    amount: Balance,
    old_state: AccountState,
    new_state: AccountState,
    _marker: core::marker::PhantomData<C>,
}

impl<
    C: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> MintHostProtocol<C>
{
    pub fn init<R: RngCore + CryptoRng>(
        rng: &mut R,
        pk: &AccountPublicKeys,
        account_state: &AccountAssetState,
        amount: Balance,
        nonce: &[u8],
        tree_lookup: &impl CurveTreeLookup<ACCOUNT_TREE_L, ACCOUNT_TREE_M, C>,
    ) -> Result<(Self, MintDeviceRequest), Error> {
        let pk_aff = pk.acct.get_affine()?;
        let pk_enc = pk.enc.get_affine()?;

        let state_change = account_state.mint(amount)?;
        let old_state = account_state.current_state.clone();
        let new_state = AccountState::try_from(state_change.new_state.clone())?;
        let updated_commitment = state_change.commitment()?;
        let leaf_path = state_change.get_path(tree_lookup)?;

        let root = tree_lookup.root()?;
        let root = root.root_node()?;

        let (protocol, mut even_prover, odd_prover, nullifier) =
            BPMintTxnProofPartialProtocol::init::<_, C::DLogParams0, C::DLogParams1, _>(
                rng,
                amount,
                &state_change.current_state,
                &state_change.new_state,
                state_change.new_commitment,
                leaf_path,
                &root,
                nonce,
                C::parameters(),
                dart_gens().account_comm_key(),
            )?;

        let challenge_h = even_prover
            .transcript()
            .challenge_scalar::<PallasScalar>(TXN_CHALLENGE_LABEL);
        let challenge_h_bytes = serialize_challenge(&challenge_h)?;

        let device_request = MintDeviceRequest {
            challenge_h_bytes,
            nonce: nonce.to_vec(),
            pk_aff: CompressedAffine::try_from(pk_aff)?,
            pk_enc: CompressedAffine::try_from(pk_enc)?,
            txn_type: DeviceTxnType::Mint {
                asset_id: account_state.asset_id(),
                amount,
            },
        };

        Ok((
            Self {
                protocol,
                even_prover,
                odd_prover,
                nullifier,
                updated_commitment,
                pk: pk.acct,
                pk_enc: pk.enc,
                asset_id: account_state.asset_id(),
                amount,
                old_state,
                new_state,
                _marker: core::marker::PhantomData,
            },
            device_request,
        ))
    }

    /// Completes the proof, then sets the pending state of `account_state`, the state passed to
    /// `init`.
    pub fn finish<R: RngCore + CryptoRng, T: DartLimits>(
        mut self,
        rng: &mut R,
        device_response: &AssetMintingDeviceResponse,
        root_block: BlockNumber,
        tree_params: &CurveTreeParameters<C>,
        account_state: &mut AccountAssetState,
    ) -> Result<AssetMintingProof<T, C>, Error> {
        let auth_proof = device_response.0.0.decode()?;

        let challenge_h_final =
            append_auth_proof_and_get_challenge(&auth_proof, self.even_prover.transcript())?;

        let mut partial = self.protocol.gen_proof(&challenge_h_final)?;
        let auth_proof_final = auth_proof;

        let (even_proof, odd_proof) = prove_with_rng(
            self.even_prover,
            self.odd_prover,
            &tree_params.even_parameters.bp_gens(),
            &tree_params.odd_parameters.bp_gens(),
            rng,
        )?;
        partial.r1cs_proof = Some(BPProof {
            even_proof,
            odd_proof,
        });

        let bp_proof = BPMintTxnProof {
            partial,
            auth_proof: auth_proof_final,
        };

        let proof = AssetMintingProof {
            pk: self.pk,
            pk_enc: self.pk_enc,
            asset_id: self.asset_id,
            amount: self.amount,
            root_block: try_block_number(root_block)?,
            updated_account_state_commitment: self.updated_commitment,
            nullifier: AccountStateNullifier::from_affine(self.nullifier)?,
            inner: BoundedCanonical::wrap(&bp_proof)?,
        };
        account_state.set_pending_state(&self.old_state, self.new_state)?;
        Ok(proof)
    }
}
