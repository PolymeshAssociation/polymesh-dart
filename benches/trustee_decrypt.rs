use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use std::hint::black_box;

use ark_ec::AffineRepr;
use ark_ff::Zero;
use dock_crypto_utils::solve_discrete_log::clear_cached_tables;
use polymesh_dart::curve_tree::get_account_curve_tree_parameters;
use polymesh_dart::*;
use polymesh_dart_bp::account_registration::powers_of_base;
use polymesh_dart_bp::discrete_log::solve_discrete_log_precomputed;

fn decrypt_per_chunk(
    escrow: &EncryptedAccountState,
    sk_t: &EncryptionSecretKey,
) -> (PallasScalar, PallasScalar) {
    let enc_gen = dart_gens().force_transfer_enc_gen().into_group();
    let max = (1_u64 << ACCOUNT_CHUNK_BITS) - 1;
    let powers = powers_of_base::<PallasScalar, ACCOUNT_CHUNK_BITS, ACCOUNT_NUM_CHUNKS>();
    let scalar = |enc: &EncryptedScalar| {
        let mut reconstructed = PallasScalar::zero();
        for (i, c) in enc.ciphertexts.iter().enumerate() {
            let e = c.decrypt(&sk_t.inner().0).into_group();
            let chunk = solve_discrete_log_precomputed(max, enc_gen, e).unwrap();
            reconstructed += PallasScalar::from(chunk) * powers[i];
        }
        reconstructed
    };
    (scalar(&escrow.rho), scalar(&escrow.randomness))
}

fn trustee_decrypt_benchmark(c: &mut Criterion) {
    let mut rng = rand::thread_rng();
    let ctx = b"trustee-decrypt-bench";
    let tree_params = get_account_curve_tree_parameters();
    let keys = AccountKeys::rand(&mut rng).expect("Failed to generate account keys");
    let trustee = EncryptionKeyPair::rand(&mut rng).expect("Failed to generate trustee keys");
    let (proof, _account_state) = AccountAssetRegistrationProof::<()>::new(
        &mut rng,
        &keys,
        1,
        0,
        ctx,
        tree_params,
        Some(trustee.public),
    )
    .expect("Failed to generate registration proof");
    let escrow = proof
        .get_encrypted_state()
        .expect("Failed to get escrowed state")
        .expect("registration proof must have an escrow")
        .decode()
        .expect("Failed to decode escrowed state");

    // Both paths share dock's process-wide baby-steps table cache, which keeps the largest table built
    // for a base. `cold` clears it before each call. `warm` clears it once before the path's runs.
    let per_chunk = || decrypt_per_chunk(&escrow, &trustee.secret);
    let batched = || {
        escrow
            .recover_registration_state(
                &trustee.secret,
                &proof.account,
                proof.asset_id,
                ctx,
                &proof.account_state_commitment,
            )
            .expect("Failed to recover the registration state")
    };

    // Sanity: both paths open the same escrow.
    let recovered = batched().current_state;
    assert_eq!(
        decrypt_per_chunk(&escrow, &trustee.secret),
        (
            recovered.rho.decode().expect("Failed to decode rho"),
            recovered
                .randomness
                .decode()
                .expect("Failed to decode randomness")
        )
    );
    let mut group = c.benchmark_group("trustee_decrypt");
    group.sample_size(10);
    group.bench_function("per_chunk/cold", |b| {
        b.iter_batched(
            clear_cached_tables,
            |_| black_box(per_chunk()),
            BatchSize::PerIteration,
        )
    });
    group.bench_function("batched/cold", |b| {
        b.iter_batched(
            clear_cached_tables,
            |_| black_box(batched()),
            BatchSize::PerIteration,
        )
    });
    clear_cached_tables();
    group.bench_function("per_chunk/warm", |b| b.iter(|| black_box(per_chunk())));
    clear_cached_tables();
    group.bench_function("batched/warm", |b| b.iter(|| black_box(batched())));
    group.finish();
}

criterion_group!(benches, trustee_decrypt_benchmark);
criterion_main!(benches);
