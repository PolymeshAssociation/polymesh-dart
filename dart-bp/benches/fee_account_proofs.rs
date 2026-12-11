#![allow(deprecated)]

use ark_ec::CurveGroup;
use ark_ec_divisors::curves::{pallas::PallasParams, vesta::VestaParams};
use ark_pallas::Affine as PallasA;
use ark_std::{UniformRand, format};
use bulletproofs::hash_to_curve_pasta::hash_to_pallas;
use criterion::{Criterion, criterion_group, criterion_main};
use curve_tree_relations::curve_tree::CurveTree;
use curve_tree_relations::parameters::SelRerandProofParametersNew;
use dock_crypto_utils::randomized_mult_checker::RandomizedMultChecker;
use polymesh_dart_bp::account::state::AccountCommitmentKeyTrait;
use polymesh_dart_bp::account::state::NUM_GENERATORS;
use polymesh_dart_bp::fee_account::{FeeAccountState, FeeAccountTopupTxnProof, FeePaymentProof};
use polymesh_dart_bp::keys::{VerKey, keygen_sig};
use polymesh_dart_bp::poseidon_impls::poseidon_2::params::pallas::get_poseidon2_params_for_2_1_hashing;
use polymesh_dart_bp::util::verify_rmc;
use rand_core::CryptoRngCore;

type PallasParameters = ark_pallas::PallasConfig;
type VestaParameters = ark_vesta::VestaConfig;
type F0 = ark_pallas::Fr;
type F1 = ark_vesta::Fr;

/// Setup commitment key (duplicated from test module)
fn setup_comm_key(label: &[u8]) -> [PallasA; NUM_GENERATORS] {
    let account_comm_key: [PallasA; NUM_GENERATORS] = (0..NUM_GENERATORS)
        .map(|i| hash_to_pallas(label, format!("account-comm-{}", i).as_bytes()).into_affine())
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    account_comm_key
}

fn new_fee_account<R: CryptoRngCore>(
    rng: &mut R,
    asset_id: u32,
    pk: VerKey<PallasA>,
    balance: u64,
) -> FeeAccountState<PallasA> {
    let params = get_poseidon2_params_for_2_1_hashing().unwrap();
    FeeAccountState::new(rng, pk.0, balance, asset_id, 0, params)
        .unwrap()
        .0
}

fn create_shared_setup() -> (
    SelRerandProofParametersNew<PallasParameters, VestaParameters, PallasParams, VestaParams>,
    [PallasA; NUM_GENERATORS],
) {
    const NUM_GENS: usize = 1 << 13; // minimum sufficient power of 2 (for height 4 curve tree)

    // Create public params (generators, etc)
    let account_tree_params = SelRerandProofParametersNew::<
        PallasParameters,
        VestaParameters,
        PallasParams,
        VestaParams,
    >::new(NUM_GENS as u32, NUM_GENS as u32)
    .unwrap();
    let account_comm_key = setup_comm_key(b"testing");

    (account_tree_params, account_comm_key)
}

/// Create a fee account and tree
fn create_fee_account_and_tree<R: CryptoRngCore>(
    rng: &mut R,
    asset_id: u32,
    pk: VerKey<PallasA>,
    balance: u64,
    account_comm_key: &[PallasA; NUM_GENERATORS],
    account_tree_params: &SelRerandProofParametersNew<
        PallasParameters,
        VestaParameters,
        PallasParams,
        VestaParams,
    >,
) -> (
    FeeAccountState<PallasA>,
    CurveTree<64, 1, PallasParameters, VestaParameters>,
) {
    let account = new_fee_account(rng, asset_id, pk, balance);
    let account_comm = account.commit(account_comm_key).unwrap();

    // This tree size can be chosen independently of the one used for regular accounts and will likely be bigger
    let set = vec![account_comm.0];
    let account_tree = CurveTree::<64, 1, PallasParameters, VestaParameters>::from_leaves(
        &set,
        account_tree_params,
        Some(6),
    )
    .unwrap();

    (account, account_tree)
}

fn bench_fee_account_topup_verification(c: &mut Criterion) {
    let mut setup_rng = rand::thread_rng();

    let (account_tree_params, account_comm_key) = create_shared_setup();

    let asset_id = 1;
    let balance = 1000;
    let increase_bal_by = 10;

    // Issuer creates keys
    let (sk_i, pk_i) = keygen_sig(&mut setup_rng, account_comm_key.sk_gen());

    let (account, account_tree) = create_fee_account_and_tree(
        &mut setup_rng,
        asset_id,
        pk_i,
        balance,
        &account_comm_key,
        &account_tree_params,
    );

    let nonce = b"test-nonce";
    let updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
    let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
    let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
    let root = account_tree.root_node();

    let (proof, nullifier) = FeeAccountTopupTxnProof::new::<_, _, _>(
        &mut setup_rng,
        sk_i.0,
        increase_bal_by,
        &account,
        &updated_account,
        updated_account_comm,
        path,
        &root,
        nonce,
        &account_tree_params,
        account_comm_key.clone(),
    )
    .unwrap();

    c.bench_function("FeeAccountTopupTxnProof verification", |b| {
        b.iter(|| {
            let mut local_rng = rand::thread_rng();
            proof
                .verify::<_, PallasParams, VestaParams>(
                    pk_i.0,
                    asset_id,
                    increase_bal_by,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut local_rng,
                    None,
                )
                .unwrap();
        });
    });
}

fn bench_fee_account_topup_verification_with_rmc(c: &mut Criterion) {
    let mut setup_rng = rand::thread_rng();

    let (account_tree_params, account_comm_key) = create_shared_setup();

    let asset_id = 1;
    let balance = 1000;
    let increase_bal_by = 10;

    // Issuer creates keys
    let (sk_i, pk_i) = keygen_sig(&mut setup_rng, account_comm_key.sk_gen());

    let (account, account_tree) = create_fee_account_and_tree(
        &mut setup_rng,
        asset_id,
        pk_i,
        balance,
        &account_comm_key,
        &account_tree_params,
    );

    let nonce = b"test-nonce";
    let updated_account = account.get_state_for_topup(increase_bal_by).unwrap();
    let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
    let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
    let root = account_tree.root_node();

    let (proof, nullifier) = FeeAccountTopupTxnProof::new::<_, _, _>(
        &mut setup_rng,
        sk_i.0,
        increase_bal_by,
        &account,
        &updated_account,
        updated_account_comm,
        path,
        &root,
        nonce,
        &account_tree_params,
        account_comm_key.clone(),
    )
    .unwrap();

    c.bench_function("FeeAccountTopupTxnProof verification with RMC", |b| {
        b.iter(|| {
            let mut local_rng = rand::thread_rng();
            let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut local_rng));
            let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut local_rng));

            proof
                .verify::<_, PallasParams, VestaParams>(
                    pk_i.0,
                    asset_id,
                    increase_bal_by,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut local_rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                )
                .unwrap();
            verify_rmc(rmc_0, rmc_1).unwrap();
        });
    });
}

fn bench_fee_payment_verification(c: &mut Criterion) {
    let mut setup_rng = rand::thread_rng();

    let (account_tree_params, account_comm_key) = create_shared_setup();

    let asset_id = 1;
    let balance = 1000;
    let fee_amount = 10;

    // Investor has fee payment account with some balance
    let (sk, pk) = keygen_sig(&mut setup_rng, account_comm_key.sk_gen());

    let (account, account_tree) = create_fee_account_and_tree(
        &mut setup_rng,
        asset_id,
        pk,
        balance,
        &account_comm_key,
        &account_tree_params,
    );

    // Or could be hash(a_txn_id, a_payee_id)
    let nonce = b"a_txn_id,a_payee_id";
    let updated_account = account.get_state_for_payment(fee_amount).unwrap();
    let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
    let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
    let root = account_tree.root_node();

    let (proof, nullifier) = FeePaymentProof::new::<_, _, _>(
        &mut setup_rng,
        fee_amount,
        sk.0,
        &account,
        &updated_account,
        updated_account_comm,
        path,
        &root,
        nonce,
        &account_tree_params,
        account_comm_key.clone(),
    )
    .unwrap();

    // Fixed-base MSM vs combined MSM, per-proof BP verification.
    #[cfg(feature = "build-tables")]
    {
        use bulletproofs::r1cs::verify_given_verification_tuple;
        use curve_tree_relations::fixed_base_tables::{FixedBaseTables, FixedBaseTablesPair};
        use polymesh_dart_bp::util::verify_tuples_with_tables;

        let (even, odd) = proof
            .verify_and_return_tuples(
                asset_id,
                fee_amount,
                updated_account_comm,
                nullifier,
                &root,
                nonce,
                &account_tree_params,
                account_comm_key.clone(),
                &mut setup_rng,
                None,
            )
            .unwrap();

        let even_pc = account_tree_params.even_parameters.pc_gens();
        let odd_pc = account_tree_params.odd_parameters.pc_gens();
        let even_bp = account_tree_params.even_parameters.bp_gens();
        let odd_bp = account_tree_params.odd_parameters.bp_gens();
        let even_n = even.padded_n().unwrap();
        let odd_n = odd.padded_n().unwrap();
        let tables = FixedBaseTablesPair {
            even: FixedBaseTables::with_capacity(even_bp, even_n),
            odd: FixedBaseTables::with_capacity(odd_bp, odd_n),
        };
        println!(
            "FeePayment fixed-base tables: even padded_n={even_n}, odd padded_n={odd_n}; table size = {:.2} MB (even {:.2} + odd {:.2})",
            tables.table_bytes() as f64 / (1024.0 * 1024.0),
            tables.even.table_bytes() as f64 / (1024.0 * 1024.0),
            tables.odd.table_bytes() as f64 / (1024.0 * 1024.0),
        );

        c.bench_function("FeePayment per-proof BP verify: without tables", |b| {
            b.iter(|| {
                let (er, or) = rayon::join(
                    || verify_given_verification_tuple(even.clone(), even_pc, even_bp),
                    || verify_given_verification_tuple(odd.clone(), odd_pc, odd_bp),
                );
                er.unwrap();
                or.unwrap();
            });
        });

        c.bench_function("FeePayment per-proof BP verify: fixed-base tables", |b| {
            b.iter(|| {
                verify_tuples_with_tables(even.clone(), odd.clone(), even_pc, odd_pc, &tables)
                    .unwrap();
            });
        });
    }

    c.bench_function("FeePaymentProof verification", |b| {
        b.iter(|| {
            let mut local_rng = rand::thread_rng();
            proof
                .verify::<_, PallasParams, VestaParams>(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut local_rng,
                    None,
                )
                .unwrap();
        });
    });
}

fn bench_fee_payment_verification_with_rmc(c: &mut Criterion) {
    let mut setup_rng = rand::thread_rng();

    let (account_tree_params, account_comm_key) = create_shared_setup();

    let asset_id = 1;
    let balance = 1000;
    let fee_amount = 10;

    // Investor has fee payment account with some balance
    let (sk, pk) = keygen_sig(&mut setup_rng, account_comm_key.sk_gen());

    let (account, account_tree) = create_fee_account_and_tree(
        &mut setup_rng,
        asset_id,
        pk,
        balance,
        &account_comm_key,
        &account_tree_params,
    );

    // Or could be hash(a_txn_id, a_payee_id)
    let nonce = b"a_txn_id,a_payee_id";
    let updated_account = account.get_state_for_payment(fee_amount).unwrap();
    let updated_account_comm = updated_account.commit(&account_comm_key).unwrap();
    let path = account_tree.get_path_to_leaf_for_proof(0, 0).unwrap();
    let root = account_tree.root_node();

    let (proof, nullifier) = FeePaymentProof::new::<_, _, _>(
        &mut setup_rng,
        fee_amount,
        sk.0,
        &account,
        &updated_account,
        updated_account_comm,
        path,
        &root,
        nonce,
        &account_tree_params,
        account_comm_key.clone(),
    )
    .unwrap();

    c.bench_function("FeePaymentProof verification with RMC", |b| {
        b.iter(|| {
            let mut local_rng = rand::thread_rng();
            let mut rmc_0 = RandomizedMultChecker::new(F0::rand(&mut local_rng));
            let mut rmc_1 = RandomizedMultChecker::new(F1::rand(&mut local_rng));

            proof
                .verify::<_, PallasParams, VestaParams>(
                    asset_id,
                    fee_amount,
                    updated_account_comm,
                    nullifier,
                    &root,
                    nonce,
                    &account_tree_params,
                    account_comm_key.clone(),
                    &mut local_rng,
                    Some((&mut rmc_0, &mut rmc_1)),
                )
                .unwrap();
            verify_rmc(rmc_0, rmc_1).unwrap();
        });
    });
}

criterion_group!(
    benches,
    bench_fee_account_topup_verification,
    bench_fee_account_topup_verification_with_rmc,
    bench_fee_payment_verification,
    bench_fee_payment_verification_with_rmc
);
criterion_main!(benches);
