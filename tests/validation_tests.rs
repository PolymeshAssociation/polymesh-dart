use anyhow::Result;
use test_log::test;

use polymesh_dart::*;

mod common;
use common::*;

struct SettlementSetup {
    chain: DartChainState,
    account_tree: DartProverAccountTree,
    issuer_acct: DartUserAccount,
    investor_acct: DartUserAccount,
    mediator_accts: Option<Vec<DartUserAccount>>,
    asset_id: AssetId,
    settlement: SettlementProof<()>,
    leg_ref: LegRef,
    leg_enc: LegEncrypted,
    amount: Balance,
}

/// Build a minimal chain with a configurable number of mediators, mint assets to the
/// issuer, and produce an un-submitted `SettlementProof`.
fn setup_settlement(num_mediators: usize) -> Result<SettlementSetup> {
    setup_settlement_with_config(num_mediators, LegConfig::default())
}

/// `setup_settlement` with the leg encrypted under `config`.
fn setup_settlement_with_config(
    num_mediators: usize,
    config: LegConfig,
) -> Result<SettlementSetup> {
    let mut rng = rand::thread_rng();

    let mut chain = DartChainState::new()?;
    let mut account_tree = DartProverAccountTree::new()?;
    account_tree.apply_updates(&chain)?;

    let mut signer_names = vec!["Issuer".to_string()];
    for idx in 0..num_mediators {
        signer_names.push(format!("Mediator{}", idx + 1));
    }
    signer_names.push("Investor".to_string());
    let signer_name_refs: Vec<&str> = signer_names.iter().map(String::as_str).collect();

    let users = chain.create_signers(&signer_name_refs)?;
    let mut issuer = DartUser::new(&users[0]);
    let mut mediator_users = users[1..1 + num_mediators]
        .iter()
        .map(DartUser::new)
        .collect::<Vec<_>>();
    let mut investor = DartUser::new(&users[1 + num_mediators]);

    let issuer_acct = issuer.create_and_register_account(&mut rng, &mut chain, "1")?;
    let mediator_accts = mediator_users
        .iter_mut()
        .enumerate()
        .map(|(idx, mediator)| {
            mediator.create_and_register_account(&mut rng, &mut chain, &(idx + 1).to_string())
        })
        .collect::<Result<Vec<_>>>()?;
    let investor_acct = investor.create_and_register_account(&mut rng, &mut chain, "1")?;

    let mediator_keys = mediator_accts
        .iter()
        .map(|acct| {
            let keys = acct.public_keys();
            (keys.acct, keys.enc)
        })
        .collect::<Vec<_>>();
    let asset_id = issuer.create_asset(&mut chain, &mediator_keys, &[])?;
    let asset = chain.get_asset_state(asset_id)?;

    issuer_acct.initialize_asset(&mut rng, &mut chain, asset_id)?;
    investor_acct.initialize_asset(&mut rng, &mut chain, asset_id)?;

    chain.end_block()?;
    account_tree.apply_updates(&chain)?;

    let amount: Balance = 500;
    issuer_acct.mint_asset(
        &mut rng,
        &mut chain,
        account_tree.prover_account_tree(),
        asset_id,
        1000,
    )?;

    chain.end_block()?;
    account_tree.apply_updates(&chain)?;

    let settlement = SettlementBuilder::new(b"LegWrapperTest")
        .leg(LegBuilder {
            sender: issuer_acct.public_keys(),
            receiver: investor_acct.public_keys(),
            asset,
            amount,
            config,
            public_enc_keys: vec![],
        })
        .encrypt_and_prove(&mut rng, chain.asset_tree())?;

    let settlement_ref = settlement.settlement_ref();
    let leg_ref = LegRef::new(settlement_ref, 0);
    let leg_enc = settlement.legs[0].leg_enc().clone();

    Ok(SettlementSetup {
        chain,
        account_tree,
        issuer_acct,
        investor_acct,
        mediator_accts: (!mediator_accts.is_empty()).then_some(mediator_accts),
        asset_id,
        settlement,
        leg_ref,
        leg_enc,
        amount,
    })
}

fn build_instant_proof(
    rng: &mut rand::rngs::ThreadRng,
    s: &SettlementSetup,
) -> Result<InstantSettlementProof<()>> {
    let sender = s.issuer_acct.instant_sender_affirmation_proof(
        rng,
        &s.leg_enc,
        s.account_tree.prover_account_tree(),
        &s.leg_ref,
        s.asset_id,
        s.amount,
    )?;
    let receiver = s.investor_acct.instant_receiver_affirmation_proof(
        rng,
        &s.leg_enc,
        s.account_tree.prover_account_tree(),
        &s.leg_ref,
        s.asset_id,
        s.amount,
    )?;
    let mut builder = InstantSettlementProofBuilder::new(s.settlement.clone());
    builder.add_leg(sender, receiver)?;
    let asset_mediators = s.chain.get_asset_state(s.asset_id)?.keys.mediators;
    let revealed = s.leg_enc.is_asset_id_revealed()?;
    for acct in s.mediator_accts.iter().flatten() {
        let keys = acct.keys();
        let proof = if revealed {
            let mediator_index = asset_mediators
                .iter()
                .position(|key| *key == keys.acct.public)
                .expect("Account is a mediator of the asset");
            let mediator_id = mediator_index as MediatorId;
            MediatorAffirmationProof::new_revealed(rng, &s.leg_ref, &keys, mediator_id, true)?
        } else {
            let (mediator_index, _) = s
                .leg_enc
                .find_mediator(&keys.enc, &keys.acct.public)?
                .expect("Account is a mediator of the leg");
            let mediator_id = mediator_index as MediatorId;
            let med_enc = s.leg_enc.mediator_encryption(mediator_id)?;
            MediatorAffirmationProof::new(rng, &s.leg_ref, &med_enc, &keys, mediator_id, true)?
        };
        builder.add_mediator_affirmation(s.leg_ref.leg_id(), proof)?;
    }
    Ok(builder.build()?)
}

fn build_batched_proof(
    rng: &mut rand::rngs::ThreadRng,
    s: &SettlementSetup,
) -> Result<BatchedSettlementProof<()>> {
    let keys = s.issuer_acct.keys();
    let mut sender_state = s.issuer_acct.get_account_asset_state(s.asset_id)?;
    let sender = SenderAffirmationProof::new(
        rng,
        &keys,
        &s.leg_ref,
        s.amount,
        &s.leg_enc,
        &mut sender_state,
        s.account_tree.prover_account_tree(),
    )?;

    let recv_keys = s.investor_acct.keys();
    let mut recv_state = s.investor_acct.get_account_asset_state(s.asset_id)?;
    let receiver = ReceiverAffirmationProof::new(
        rng,
        &recv_keys,
        &s.leg_ref,
        &s.leg_enc,
        s.amount,
        &mut recv_state,
        s.account_tree.prover_account_tree(),
    )?;

    Ok(BatchedSettlementProof {
        settlement: s.settlement.clone(),
        leg_affirmations: vec![BatchedSettlementLegAffirmations {
            sender: Some(sender),
            receiver: Some(receiver),
        }]
        .try_into()
        .expect("Invalid leg count"),
    })
}

#[test]
fn test_leg_wrapper_count_leg_affirmations() -> Result<()> {
    // Check `count_leg_affirmations` for instant and batched wrappers across the same scenarios.
    let mut rng = rand::thread_rng();

    let s = setup_settlement(0)?;
    let instant_proof = build_instant_proof(&mut rng, &s)?;
    let counts = instant_proof.count_leg_affirmations();
    assert_eq!(counts.leg_count, 1);
    assert_eq!(counts.sender_count, 1);
    assert_eq!(counts.receiver_count, 1);
    assert_eq!(counts.mediator_count, 0);

    let s = setup_settlement(1)?;
    let instant_proof = build_instant_proof(&mut rng, &s)?;
    let counts = instant_proof.count_leg_affirmations();
    assert_eq!(counts.leg_count, 1);
    assert_eq!(counts.sender_count, 1);
    assert_eq!(counts.receiver_count, 1);
    assert_eq!(counts.mediator_count, 1);

    let s = setup_settlement(0)?;
    let batched_proof = build_batched_proof(&mut rng, &s)?;
    let counts = batched_proof.count_leg_affirmations();
    assert_eq!(counts.leg_count, 1);
    assert_eq!(counts.sender_count, 1);
    assert_eq!(counts.receiver_count, 1);
    assert_eq!(counts.mediator_count, 0);

    let s = setup_settlement(0)?;
    let mut batched_proof = build_batched_proof(&mut rng, &s)?;
    batched_proof.leg_affirmations[0].receiver = None;
    let counts = batched_proof.count_leg_affirmations();
    assert_eq!(counts.leg_count, 1);
    assert_eq!(counts.sender_count, 1);
    assert_eq!(counts.receiver_count, 0);
    assert_eq!(counts.mediator_count, 0);

    let s = setup_settlement(0)?;
    let mut batched_proof = build_batched_proof(&mut rng, &s)?;
    batched_proof.leg_affirmations[0].sender = None;
    batched_proof.leg_affirmations[0].receiver = None;
    let counts = batched_proof.count_leg_affirmations();
    assert_eq!(counts.leg_count, 1);
    assert_eq!(counts.sender_count, 0);
    assert_eq!(counts.receiver_count, 0);
    assert_eq!(counts.mediator_count, 0);

    Ok(())
}

#[test]
fn test_instant_settlement_verify() -> Result<()> {
    let mut rng = rand::thread_rng();
    let s = setup_settlement(2)?;
    let proof = build_instant_proof(&mut rng, &s)?;
    s.chain.verify_instant_settlement(&proof, &[])?;
    assert!(s.chain.verify_instant_settlement(&proof, b"other").is_err());

    let mut duplicate = proof.clone();
    duplicate.leg_affirmations[0].mediators[1] = duplicate.leg_affirmations[0].mediators[0].clone();
    let duplicated = duplicate.leg_affirmations[0].mediators[0].key_index;
    let err = s
        .chain
        .verify_instant_settlement(&duplicate, &[])
        .unwrap_err();
    assert!(matches!(
        err.downcast_ref::<Error>(),
        Some(Error::DuplicateMediatorAffirmation {
            leg_id: 0,
            mediator
        }) if *mediator == duplicated
    ));

    let mut rejected = proof.clone();
    rejected.leg_affirmations[0].mediators[0].accept = false;
    let err = s
        .chain
        .verify_instant_settlement(&rejected, &[])
        .unwrap_err();
    assert!(matches!(
        err.downcast_ref::<Error>(),
        Some(Error::MediatorRejected { leg_id: 0, .. })
    ));

    let mut missing_leg = proof.clone();
    missing_leg.leg_affirmations = Default::default();
    let err = s
        .chain
        .verify_instant_settlement(&missing_leg, &[])
        .unwrap_err();
    assert!(matches!(
        err.downcast_ref::<Error>(),
        Some(Error::LegCountMismatch {
            expected: 1,
            actual: 0
        })
    ));

    let mut wrong_leg = proof.clone();
    wrong_leg.leg_affirmations[0].receiver.leg_ref = LegRef::new(s.settlement.settlement_ref(), 1);
    let err = s
        .chain
        .verify_instant_settlement(&wrong_leg, &[])
        .unwrap_err();
    assert!(matches!(
        err.downcast_ref::<Error>(),
        Some(Error::AffirmationLegMismatch(0))
    ));

    let mut missing_mediator = proof.clone();
    let mut mediators = missing_mediator.leg_affirmations[0].mediators.to_vec();
    mediators.pop();
    missing_mediator.leg_affirmations[0].mediators = mediators.try_into().expect("Fewer mediators");
    let err = s
        .chain
        .verify_instant_settlement(&missing_mediator, &[])
        .unwrap_err();
    assert!(matches!(
        err.downcast_ref::<Error>(),
        Some(Error::MediatorCountMismatch {
            leg_id: 0,
            expected: 2,
            actual: 1
        })
    ));

    let mut swapped = proof.clone();
    let mut mediators = swapped.leg_affirmations[0].mediators.to_vec();
    mediators.swap(0, 1);
    swapped.leg_affirmations[0].mediators = mediators.try_into().expect("Same mediator count");
    s.chain.verify_instant_settlement(&swapped, &[])?;
    Ok(())
}

#[test]
fn test_instant_settlement_verify_revealed_asset_id() -> Result<()> {
    let mut rng = rand::thread_rng();
    let config = LegConfig {
        reveal_asset_id: true,
        ..Default::default()
    };
    let s = setup_settlement_with_config(2, config)?;
    let proof = build_instant_proof(&mut rng, &s)?;
    s.chain.verify_instant_settlement(&proof, &[])?;

    // A key index past the asset's mediators passes the leg reference checks.
    let mut unknown_mediator = proof.clone();
    unknown_mediator.leg_affirmations[0].mediators[1].key_index = 2;
    let err = s
        .chain
        .verify_instant_settlement(&unknown_mediator, &[])
        .unwrap_err();
    assert!(matches!(
        err.downcast_ref::<Error>(),
        Some(Error::MediatorNotFound(2))
    ));
    Ok(())
}

#[test]
fn test_instant_settlement_builder_refusals() -> Result<()> {
    let mut rng = rand::thread_rng();
    let s = setup_settlement(2)?;
    let proof = build_instant_proof(&mut rng, &s)?;
    let leg_aff = &proof.leg_affirmations[0];
    let new_builder = || InstantSettlementProofBuilder::new(s.settlement.clone());
    let other_leg_ref = LegRef::new(s.settlement.settlement_ref(), 1);

    assert!(matches!(
        new_builder().build(),
        Err(Error::LegCountMismatch {
            expected: 1,
            actual: 0
        })
    ));
    assert!(matches!(
        new_builder().add_mediator_affirmation(0, leg_aff.mediators[0].clone()),
        Err(Error::LegNotAdded(0))
    ));
    let mut wrong_sender = leg_aff.sender.clone();
    wrong_sender.leg_ref = other_leg_ref.clone();
    assert!(matches!(
        new_builder().add_leg(wrong_sender, leg_aff.receiver.clone()),
        Err(Error::AffirmationLegMismatch(0))
    ));

    let mut builder = new_builder();
    builder.add_leg(leg_aff.sender.clone(), leg_aff.receiver.clone())?;
    assert!(matches!(
        builder.add_leg(leg_aff.sender.clone(), leg_aff.receiver.clone()),
        Err(Error::LegCountMismatch {
            expected: 1,
            actual: 2
        })
    ));

    let mut wrong_mediator = leg_aff.mediators[0].clone();
    wrong_mediator.leg_ref = other_leg_ref;
    assert!(matches!(
        builder.add_mediator_affirmation(0, wrong_mediator),
        Err(Error::AffirmationLegMismatch(0))
    ));
    let mediator = leg_aff.mediators[0].key_index;
    let mut rejecting = leg_aff.mediators[0].clone();
    rejecting.accept = false;
    assert!(matches!(
        builder.add_mediator_affirmation(0, rejecting),
        Err(Error::MediatorRejected { leg_id: 0, mediator: m }) if m == mediator
    ));

    builder.add_mediator_affirmation(0, leg_aff.mediators[0].clone())?;
    assert!(matches!(
        builder.add_mediator_affirmation(0, leg_aff.mediators[0].clone()),
        Err(Error::DuplicateMediatorAffirmation { leg_id: 0, mediator: m }) if m == mediator
    ));
    assert!(matches!(
        builder.clone().build(),
        Err(Error::MediatorCountMismatch {
            leg_id: 0,
            expected: 2,
            actual: 1
        })
    ));

    builder.add_mediator_affirmation(0, leg_aff.mediators[1].clone())?;
    builder.build()?;
    Ok(())
}

#[test]
fn test_leg_wrapper_check_leg_references() -> Result<()> {
    // Check `check_leg_references` for instant and batched wrappers, including every false branch.
    let mut rng = rand::thread_rng();

    let s = setup_settlement(0)?;
    let instant_proof = build_instant_proof(&mut rng, &s)?;
    assert!(instant_proof.check_leg_references(s.chain.get_asset_lookup()));

    let s = setup_settlement(0)?;
    let mut instant_proof = build_instant_proof(&mut rng, &s)?;
    let dup = instant_proof.leg_affirmations[0].clone();
    instant_proof
        .leg_affirmations
        .try_push(dup)
        .expect("BoundedVec full");
    assert!(!instant_proof.check_leg_references(s.chain.get_asset_lookup()));

    let s_ref = [0u8; 32];
    let s = setup_settlement(0)?;
    let mut instant_proof = build_instant_proof(&mut rng, &s)?;
    instant_proof.leg_affirmations[0].sender.leg_ref = LegRef::new(SettlementRef(s_ref), 0);
    assert!(!instant_proof.check_leg_references(s.chain.get_asset_lookup()));

    let s = setup_settlement(0)?;
    let mut instant_proof = build_instant_proof(&mut rng, &s)?;
    instant_proof.leg_affirmations[0].receiver.leg_ref = LegRef::new(SettlementRef(s_ref), 0);
    assert!(!instant_proof.check_leg_references(s.chain.get_asset_lookup()));

    let s = setup_settlement(1)?;
    let mut instant_proof = build_instant_proof(&mut rng, &s)?;
    instant_proof.leg_affirmations[0].mediators = Default::default();
    assert!(!instant_proof.check_leg_references(s.chain.get_asset_lookup()));

    let s = setup_settlement(1)?;
    let mut instant_proof = build_instant_proof(&mut rng, &s)?;
    instant_proof.leg_affirmations[0].mediators[0].leg_ref = LegRef::new(SettlementRef(s_ref), 0);
    assert!(!instant_proof.check_leg_references(s.chain.get_asset_lookup()));

    let s = setup_settlement(0)?;
    let batched_proof = build_batched_proof(&mut rng, &s)?;
    assert!(batched_proof.check_leg_references());

    let s = setup_settlement(0)?;
    let mut batched_proof = build_batched_proof(&mut rng, &s)?;
    batched_proof.leg_affirmations[0]
        .sender
        .as_mut()
        .unwrap()
        .leg_ref = LegRef::new(SettlementRef(s_ref), 0);
    assert!(!batched_proof.check_leg_references());

    let s = setup_settlement(0)?;
    let mut batched_proof = build_batched_proof(&mut rng, &s)?;
    batched_proof.leg_affirmations[0]
        .receiver
        .as_mut()
        .unwrap()
        .leg_ref = LegRef::new(SettlementRef(s_ref), 0);
    assert!(!batched_proof.check_leg_references());

    Ok(())
}
