use codec::{Decode, DecodeWithMemTracking, Encode};
use scale_info::TypeInfo;

use crate::bp::Vec;
use ark_ec::CurveConfig;
use bounded_collections::BoundedVec;

use crate::curve_tree::*;
use crate::*;
use polymesh_dart_common::LegId;
use rand_core::{CryptoRng, RngCore};

/// Represents the affirmation proofs for each leg in a settlement.
/// This includes the sender, and receiver affirmation proofs.
#[derive(Clone, Encode, Decode, DecodeWithMemTracking, Debug, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct InstantSettlementLegAffirmations<
    T: DartLimits = (),
    C: CurveTreeConfig = AccountTreeConfig,
> {
    /// The sender's affirmation proof.
    pub sender: InstantSenderAffirmationProof<T, C>,
    /// The receiver's affirmation proof.
    pub receiver: InstantReceiverAffirmationProof<T, C>,
    /// The mediator affirmation proofs.
    pub mediators: BoundedVec<MediatorAffirmationProof<T>, T::MaxAssetMediators>,
}

/// A batched settlement proof allows including the sender and receiver affirmation proofs
/// with the settlement creation proof to reduce the number of transactions
/// required to finalize a settlement.
#[derive(Clone, Debug, Encode, Decode, DecodeWithMemTracking, TypeInfo, PartialEq, Eq)]
#[scale_info(skip_type_params(T))]
pub struct InstantSettlementProof<
    T: DartLimits = (),
    C: CurveTreeConfig = AssetTreeConfig,
    A: CurveTreeConfig = AccountTreeConfig,
> {
    /// The settlement proof containing the memo, root, and legs.
    pub settlement: SettlementProof<T, C>,

    /// The leg affirmations for each leg in the settlement.
    pub leg_affirmations: BoundedVec<InstantSettlementLegAffirmations<T, A>, T::MaxSettlementLegs>,
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <VestaParameters as CurveConfig>::ScalarField,
            F1 = <PallasParameters as CurveConfig>::ScalarField,
            P0 = VestaParameters,
            P1 = PallasParameters,
        >,
    A: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> InstantSettlementProof<T, C, A>
{
    /// Leg count.
    pub fn leg_count(&self) -> usize {
        self.settlement.legs.len()
    }

    /// Settlement reference.
    pub fn settlement_ref(&self) -> SettlementRef {
        self.settlement.settlement_ref()
    }

    /// Get leg and sender, receiver and mediator affirmation counts.
    pub fn count_leg_affirmations(&self) -> SettlementCounts {
        let mut leg_count = 0;
        let mut mediator_count = 0;

        for leg_aff in &self.leg_affirmations {
            leg_count += 1;
            mediator_count += leg_aff.mediators.len() as u64;
        }

        SettlementCounts {
            leg_count,
            sender_count: leg_count as u64,
            receiver_count: leg_count as u64,
            mediator_count,
        }
    }

    /// Verifies the settlement proof and every leg affirmation with `ctx`. Checks the leg
    /// references, the mediator affirmation's count, acceptance and uniqueness, verifies the
    /// settlement proof against `asset_tree`, then each leg's mediator affirmations and the sender
    /// and receiver affirmations against `account_tree`.
    pub fn verify_with_context<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        asset_tree: impl ValidateCurveTreeRoot<ASSET_TREE_L, ASSET_TREE_M, C>,
        account_tree: impl ValidateCurveTreeRoot<ACCOUNT_TREE_L, ACCOUNT_TREE_M, A>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        self.check_leg_affirmations(asset_lookup)?;
        self.settlement
            .batched_verify_with_context(ctx, asset_tree, asset_lookup, rng)?;
        self.verify_leg_affirmations(ctx, account_tree, asset_lookup, rng)
    }

    /// Checks that there is one leg affirmation per leg, that every affirmation references its leg
    /// of this settlement, and that each leg has one accepting affirmation per mediator with no
    /// mediator key index repeated.
    fn check_leg_affirmations(&self, asset_lookup: &AssetKeysLookup) -> Result<(), Error> {
        let leg_count = self.settlement.legs.len();
        if self.leg_affirmations.len() != leg_count {
            return Err(Error::LegCountMismatch {
                expected: leg_count,
                actual: self.leg_affirmations.len(),
            });
        }
        let settlement = self.settlement.settlement_ref();
        for (leg_id, (leg_aff, leg)) in self
            .leg_affirmations
            .iter()
            .zip(&self.settlement.legs)
            .enumerate()
        {
            let leg_id = leg_id as LegId;
            let leg_ref = LegRef::new(settlement, leg_id);
            if leg_aff.sender.leg_ref != leg_ref || leg_aff.receiver.leg_ref != leg_ref {
                return Err(Error::AffirmationLegMismatch(leg_id));
            }
            let expected = leg.mediator_count(asset_lookup)?;
            if leg_aff.mediators.len() != expected {
                return Err(Error::MediatorCountMismatch {
                    leg_id,
                    expected,
                    actual: leg_aff.mediators.len(),
                });
            }
            for (idx, mediator_aff) in leg_aff.mediators.iter().enumerate() {
                let mediator = mediator_aff.key_index;
                if mediator_aff.leg_ref != leg_ref {
                    return Err(Error::AffirmationLegMismatch(leg_id));
                }
                if !mediator_aff.accept {
                    return Err(Error::MediatorRejected { leg_id, mediator });
                }
                if leg_aff.mediators[..idx]
                    .iter()
                    .any(|m| m.key_index == mediator)
                {
                    return Err(Error::DuplicateMediatorAffirmation { leg_id, mediator });
                }
            }
        }
        Ok(())
    }

    /// Verifies each leg's mediator affirmations, then its sender and receiver affirmations against
    /// `account_tree`, all with `ctx`. A mediator affirmation on a leg with a revealed asset-id is
    /// verified against the key at its `key_index` in the asset's mediators from `asset_lookup`,
    /// otherwise against the leg's mediator encryption at that index.
    fn verify_leg_affirmations<R: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        account_tree: impl ValidateCurveTreeRoot<ACCOUNT_TREE_L, ACCOUNT_TREE_M, A>,
        asset_lookup: &AssetKeysLookup,
        rng: &mut R,
    ) -> Result<(), Error> {
        for (leg_aff, leg) in self.leg_affirmations.iter().zip(&self.settlement.legs) {
            let leg_enc = leg.leg_enc();
            let revealed_mediator_keys: Option<Vec<&AccountPublicKey>> = leg
                .revealed_asset_id()
                .and_then(|asset_id| asset_lookup.assets.get(&asset_id))
                .map(|keys| keys.mediators.iter().collect());
            for mediator in &leg_aff.mediators {
                if mediator.is_asset_id_revealed() {
                    let mediator_key = revealed_mediator_keys
                        .as_ref()
                        .and_then(|keys| keys.get(mediator.key_index as usize).copied())
                        .ok_or(Error::MediatorNotFound(mediator.key_index))?;
                    mediator.verify_revealed_with_context(ctx, mediator_key)?;
                } else {
                    let med_enc = leg_enc.mediator_encryption(mediator.key_index)?;
                    mediator.verify_with_context(ctx, &med_enc)?;
                }
            }
            leg_aff
                .sender
                .verify_with_context(ctx, leg_enc, &account_tree, rng)?;
            leg_aff
                .receiver
                .verify_with_context(ctx, leg_enc, &account_tree, rng)?;
        }
        Ok(())
    }

    /// Returns `true` if every leg has affirmations referencing it and one accepting affirmation per
    /// mediator with no mediator key index repeated.
    pub fn check_leg_references(&self, asset_lookup: &AssetKeysLookup) -> bool {
        self.check_leg_affirmations(asset_lookup).is_ok()
    }
}

/// Bundles a `SettlementProof` with each leg's sender, receiver and mediator affirmations into an
/// `InstantSettlementProof`. Legs are added in leg ID order and every mediator must accept.
#[derive(Clone, Debug)]
pub struct InstantSettlementProofBuilder<
    T: DartLimits = (),
    C: CurveTreeConfig = AssetTreeConfig,
    A: CurveTreeConfig = AccountTreeConfig,
> {
    settlement: SettlementProof<T, C>,
    leg_affirmations: Vec<InstantSettlementLegAffirmations<T, A>>,
}

impl<
    T: DartLimits,
    C: CurveTreeConfig<
            F0 = <VestaParameters as CurveConfig>::ScalarField,
            F1 = <PallasParameters as CurveConfig>::ScalarField,
            P0 = VestaParameters,
            P1 = PallasParameters,
        >,
    A: CurveTreeConfig<
            F0 = <PallasParameters as CurveConfig>::ScalarField,
            F1 = <VestaParameters as CurveConfig>::ScalarField,
            P0 = PallasParameters,
            P1 = VestaParameters,
        >,
> InstantSettlementProofBuilder<T, C, A>
{
    pub fn new(settlement: SettlementProof<T, C>) -> Self {
        Self {
            settlement,
            leg_affirmations: Vec::new(),
        }
    }

    /// Adds the sender and receiver affirmations of the next leg, whose leg id is the number of
    /// legs added so far.
    pub fn add_leg(
        &mut self,
        sender: InstantSenderAffirmationProof<T, A>,
        receiver: InstantReceiverAffirmationProof<T, A>,
    ) -> Result<&mut Self, Error> {
        let leg_count = self.settlement.legs.len();
        let added = self.leg_affirmations.len();
        if added >= leg_count {
            return Err(Error::LegCountMismatch {
                expected: leg_count,
                actual: added + 1,
            });
        }
        let leg_id = added as LegId;
        let leg_ref = self.leg_ref(leg_id);
        if sender.leg_ref != leg_ref || receiver.leg_ref != leg_ref {
            return Err(Error::AffirmationLegMismatch(leg_id));
        }
        self.leg_affirmations
            .push(InstantSettlementLegAffirmations {
                sender,
                receiver,
                mediators: BoundedVec::new(),
            });
        Ok(self)
    }

    /// Adds a mediator's affirmation to leg `leg_id`.
    pub fn add_mediator_affirmation(
        &mut self,
        leg_id: LegId,
        proof: MediatorAffirmationProof<T>,
    ) -> Result<&mut Self, Error> {
        let leg_ref = self.leg_ref(leg_id);
        let mediators = &mut self
            .leg_affirmations
            .get_mut(leg_id as usize)
            .ok_or(Error::LegNotAdded(leg_id))?
            .mediators;
        if proof.leg_ref != leg_ref {
            return Err(Error::AffirmationLegMismatch(leg_id));
        }
        let mediator = proof.key_index;
        if !proof.accept {
            return Err(Error::MediatorRejected { leg_id, mediator });
        }
        if mediators.iter().any(|m| m.key_index == mediator) {
            return Err(Error::DuplicateMediatorAffirmation { leg_id, mediator });
        }
        mediators
            .try_push(proof)
            .map_err(|_| Error::BoundedContainerSizeLimitExceeded)?;
        Ok(self)
    }

    /// Builds the `InstantSettlementProof`. Errors if a leg has no affirmations, or a leg with a
    /// hidden asset-id lacks an affirmation from one of its mediators. The mediator count of a leg
    /// with a revealed asset-id comes from the asset and is checked by
    /// [`InstantSettlementProof::check_leg_references`].
    pub fn build(self) -> Result<InstantSettlementProof<T, C, A>, Error> {
        let leg_count = self.settlement.legs.len();
        if self.leg_affirmations.len() != leg_count {
            return Err(Error::LegCountMismatch {
                expected: leg_count,
                actual: self.leg_affirmations.len(),
            });
        }
        for (leg_id, (leg_aff, leg)) in self
            .leg_affirmations
            .iter()
            .zip(&self.settlement.legs)
            .enumerate()
        {
            let leg_enc = leg.leg_enc();
            if !leg_enc.is_asset_id_revealed()? {
                let expected = leg_enc.mediator_count()?;
                if leg_aff.mediators.len() != expected {
                    return Err(Error::MediatorCountMismatch {
                        leg_id: leg_id as LegId,
                        expected,
                        actual: leg_aff.mediators.len(),
                    });
                }
            }
        }
        Ok(InstantSettlementProof {
            settlement: self.settlement,
            leg_affirmations: self
                .leg_affirmations
                .try_into()
                .map_err(|_| Error::BoundedContainerSizeLimitExceeded)?,
        })
    }

    fn leg_ref(&self, leg_id: LegId) -> LegRef {
        LegRef::new(self.settlement.settlement_ref(), leg_id)
    }
}
