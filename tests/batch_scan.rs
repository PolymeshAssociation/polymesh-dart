//! Leg scanning and auditor/mediator decryption at the wrapper boundary.

use codec::{Decode, Encode};
use polymesh_dart::*;
use polymesh_dart_bp::leg::{LegEncConfig, PartyVisibility};
use rand::{CryptoRng, RngCore};

fn encrypt_leg(
    rng: &mut (impl RngCore + CryptoRng),
    sender: EncryptionPublicKey,
    receiver: EncryptionPublicKey,
    asset_id: AssetId,
    amount: Balance,
    visibility: PartyVisibility,
    reveal_asset_id: bool,
    asset_enc_keys: Vec<PallasA>,
    asset_med_keys: Vec<PallasA>,
) -> LegEncrypted {
    let cfg = LegEncConfig {
        visibility,
        reveal_asset_id,
    };
    let leg = Leg::new(sender, receiver, asset_id, amount).unwrap();
    let (_leg, leg_enc, _r) = leg
        .encrypt(rng, cfg, asset_enc_keys, asset_med_keys, vec![])
        .unwrap();
    leg_enc
}

const ASSET_ID: AssetId = 9;
const AMOUNT: Balance = 5_000;

struct LegEnc {
    sender: EncryptionPublicKey,
    receiver: EncryptionPublicKey,
    auditor: AccountKeys,
    mediator: AccountKeys,
    outsider: AccountKeys,
    leg_enc: LegEncrypted,
}

fn leg_enc(reveal_asset_id: bool) -> LegEnc {
    let mut rng = rand::thread_rng();
    let sender = AccountKeys::rand(&mut rng).unwrap();
    let receiver = AccountKeys::rand(&mut rng).unwrap();
    let auditor = AccountKeys::rand(&mut rng).unwrap();
    let mediator = AccountKeys::rand(&mut rng).unwrap();
    let outsider = AccountKeys::rand(&mut rng).unwrap();
    let leg_enc = encrypt_leg(
        &mut rng,
        sender.public_keys().enc,
        receiver.public_keys().enc,
        ASSET_ID,
        AMOUNT,
        PartyVisibility::FullVisibility,
        reveal_asset_id,
        vec![
            auditor.enc.public.get_affine().unwrap(),
            mediator.enc.public.get_affine().unwrap(),
        ],
        vec![mediator.acct.public.get_affine().unwrap()],
    );
    LegEnc {
        sender: sender.public_keys().enc,
        receiver: receiver.public_keys().enc,
        auditor,
        mediator,
        outsider,
        leg_enc,
    }
}

fn decrypt(
    f: &LegEnc,
    keys: &AccountKeys,
    key_index: Option<usize>,
    affirmation_key: bool,
    max_amount: Option<Balance>,
) -> Result<(Leg, LegRole), Error> {
    f.leg_enc.try_decrypt_with_key(
        &keys.enc,
        key_index,
        affirmation_key.then_some(&keys.acct.public),
        None,
        max_amount,
    )
}

#[test]
fn try_decrypt_does_not_decrypt_amount_on_foreign_legs() {
    let mut rng = rand::thread_rng();
    let a_keys = AccountKeys::rand(&mut rng).unwrap();
    let b_keys = AccountKeys::rand(&mut rng).unwrap();
    let c_keys = AccountKeys::rand(&mut rng).unwrap();
    let (a, b, c) = (
        a_keys.public_keys(),
        b_keys.public_keys(),
        c_keys.public_keys(),
    );

    let n = 16usize;
    let mut legs = Vec::with_capacity(n);
    for i in 0..n {
        // Every asset-id revealed, and A is the receiver or absent, never the sender.
        let (sender, receiver) = if i % 2 == 0 {
            (b.enc, a.enc)
        } else {
            (b.enc, c.enc)
        };
        legs.push(encrypt_leg(
            &mut rng,
            sender,
            receiver,
            7 as AssetId,
            1000 + i as Balance,
            PartyVisibility::FullVisibility,
            true,
            vec![],
            vec![],
        ));
    }

    let found = legs
        .iter()
        .filter_map(|leg| leg.try_decrypt(&a_keys).unwrap())
        .count();

    assert_eq!(found, n / 2);
}

#[test]
fn is_party_identifies_sender_and_receiver() {
    let mut rng = rand::thread_rng();
    let a_keys = AccountKeys::rand(&mut rng).unwrap();
    let b_keys = AccountKeys::rand(&mut rng).unwrap();
    let c_keys = AccountKeys::rand(&mut rng).unwrap();
    let (a, b) = (a_keys.public_keys(), b_keys.public_keys());
    let no_auditor = None::<fn(&AssetId) -> Option<Balance>>;

    for reveal_asset_id in [false, true] {
        let leg = encrypt_leg(
            &mut rng,
            a.enc,
            b.enc,
            3,
            500,
            PartyVisibility::FullVisibility,
            reveal_asset_id,
            vec![],
            vec![],
        );
        for (keys, expected) in [
            (&a_keys, Some(LegRole::sender())),
            (&b_keys, Some(LegRole::receiver())),
            (&c_keys, None),
        ] {
            let role = leg.is_party(&keys.enc, true, None, no_auditor).unwrap();
            assert_eq!(role, expected);
            assert_eq!(role, leg.try_decrypt(keys).unwrap().map(|(_, role)| role));
        }
    }
}

#[test]
fn decrypt_error_types() {
    let bound = Some(2 * AMOUNT);
    let small = Some(AMOUNT - 1);

    // Hidden asset id.
    let le = leg_enc(false);
    let find_mediator = |keys: &AccountKeys| {
        le.leg_enc
            .find_mediator(&keys.enc, &keys.acct.public)
            .unwrap()
    };
    assert_eq!(find_mediator(&le.mediator), Some((0, 1)));
    assert_eq!(find_mediator(&le.auditor), None);
    assert_eq!(find_mediator(&le.outsider), None);

    let (leg, role) = decrypt(&le, &le.auditor, None, false, bound).unwrap();
    assert_eq!(
        (leg.sender, leg.receiver, leg.asset_id, leg.amount),
        (le.sender, le.receiver, ASSET_ID, AMOUNT)
    );
    assert_eq!(role, LegRole::auditor(0));
    let decrypt_with_max_asset_id = |max_asset_id| {
        le.leg_enc
            .try_decrypt_with_key(&le.auditor.enc, None, None, Some(max_asset_id), bound)
    };
    assert_eq!(
        decrypt_with_max_asset_id(ASSET_ID).unwrap().1,
        LegRole::auditor(0)
    );
    assert!(matches!(
        decrypt_with_max_asset_id(ASSET_ID - 1),
        Err(Error::NotAParty)
    ));
    assert!(matches!(
        le.leg_enc.try_decrypt_with_key(
            &le.mediator.enc,
            None,
            Some(&le.mediator.acct.public),
            Some(ASSET_ID - 1),
            bound
        ),
        Err(Error::AssetIdExceedsBound(max)) if max == ASSET_ID - 1
    ));
    assert!(matches!(
        decrypt(&le, &le.auditor, Some(2), false, bound),
        Err(Error::DartBulletproofsError(
            polymesh_dart_bp::Error::InvalidKeyIndex(2)
        ))
    ));
    let (_, role) = decrypt(&le, &le.mediator, None, true, bound).unwrap();
    assert_eq!(role, LegRole::mediator(0));
    let (_, role) = decrypt(&le, &le.mediator, None, false, bound).unwrap();
    assert_eq!(role, LegRole::auditor(1));
    let (_, role) = decrypt(&le, &le.mediator, Some(0), true, bound).unwrap();
    assert_eq!(role, LegRole::mediator(0));

    assert!(matches!(
        decrypt(&le, &le.outsider, None, true, bound),
        Err(Error::NotAParty)
    ));
    assert!(matches!(
        decrypt(&le, &le.outsider, Some(0), false, bound),
        Err(Error::NotAParty)
    ));
    assert!(matches!(
        decrypt(&le, &le.auditor, Some(1), false, bound),
        Err(Error::NotAParty)
    ));

    for (keys, affirmation_key) in [
        (&le.auditor, false),
        (&le.mediator, true),
        (&le.mediator, false),
    ] {
        assert!(matches!(
            decrypt(&le, keys, None, affirmation_key, small),
            Err(Error::AmountExceedsBound(max)) if Some(max) == small
        ));
    }

    // Revealed asset id.
    let le = leg_enc(true);
    assert_eq!(
        le.leg_enc
            .find_mediator(&le.mediator.enc, &le.mediator.acct.public)
            .unwrap(),
        None
    );

    let (leg, role) = decrypt(&le, &le.auditor, None, false, bound).unwrap();
    assert_eq!(
        (leg.sender, leg.receiver, leg.asset_id, leg.amount),
        (le.sender, le.receiver, ASSET_ID, AMOUNT)
    );
    assert_eq!(role, LegRole::auditor(0));
    let (_, role) = decrypt(&le, &le.mediator, None, true, bound).unwrap();
    assert_eq!(role, LegRole::auditor(1));

    assert!(matches!(
        decrypt(&le, &le.outsider, None, false, bound),
        Err(Error::NotAPartyOrAmountExceedsBound(_))
    ));
    assert!(matches!(
        decrypt(&le, &le.auditor, None, false, small),
        Err(Error::NotAPartyOrAmountExceedsBound(_))
    ));
    assert!(matches!(
        decrypt(&le, &le.auditor, Some(0), false, small),
        Err(Error::NotAPartyOrAmountExceedsBound(max)) if Some(max) == small
    ));
    assert!(matches!(
        decrypt(&le, &le.outsider, Some(0), false, bound),
        Err(Error::NotAPartyOrAmountExceedsBound(max)) if Some(max) == bound
    ));

    // Sender/receiver decryption.
    assert!(le.leg_enc.try_decrypt(&le.outsider).unwrap().is_none());
    let malformed = <LegEncrypted as Decode>::decode(&mut &vec![1u8, 2, 3].encode()[..]).unwrap();
    assert!(malformed.try_decrypt(&le.auditor).is_err());
    let mut rng = rand::thread_rng();
    let sender = AccountKeys::rand(&mut rng).unwrap();
    let receiver = AccountKeys::rand(&mut rng).unwrap();
    let hidden_parties = encrypt_leg(
        &mut rng,
        sender.public_keys().enc,
        receiver.public_keys().enc,
        ASSET_ID,
        AMOUNT,
        PartyVisibility::NoVisibility,
        false,
        vec![],
        vec![],
    );
    let (as_sender, _) = hidden_parties.try_decrypt(&sender).unwrap().unwrap();
    assert_eq!(
        (
            as_sender.sender,
            as_sender.receiver,
            as_sender.asset_id,
            as_sender.amount
        ),
        (Some(sender.public_keys().enc), None, ASSET_ID, AMOUNT)
    );
    let (as_receiver, _) = hidden_parties.try_decrypt(&receiver).unwrap().unwrap();
    assert_eq!(
        (as_receiver.sender, as_receiver.receiver, as_receiver.amount),
        (None, Some(receiver.public_keys().enc), AMOUNT)
    );
}
