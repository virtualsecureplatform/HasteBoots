//! Matched full-size NAND bootstraps. The only protocol choice made by the
//! benchmark is the code used for the two BatchFold authentication steps.
//! The fixed seeds are public test fixtures and must not be used for keys.
use algebra::{
    AsInto, Field, Goldilocks as F, GoldilocksExtension6 as E,
    utils::{Block, Prg},
};
use fhe_core::SecretKeyPack;
use pcs::{
    classical_profile::{
        Backend, ClassicalProfile, HashSuite, ProfileParameters, Role, Specification,
    },
    matrix_weighted::backend::CanonicalPcs,
    utils::hash::Shake256Hash as H,
};
use rand::{SeedableRng, rngs::StdRng};
use serde::{Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use snarks::packed_pbs::{self as pbs, canonical::classical};
use std::{
    hint::black_box,
    path::Path,
    time::{Duration, Instant},
};
use vfhe::{
    Decryptor, Encryptor,
    bfhe::{Evaluator, GOLDILOCKS_BINARY_128_BITS_PARAMETERS},
};

struct Case {
    backend: String,
    layout: u8,
    gates: usize,
    seed: u8,
    repeats: usize,
}

fn peak_kib() -> usize {
    std::fs::read_to_string("/proc/self/status")
        .unwrap_or_default()
        .lines()
        .find_map(|line| {
            line.strip_prefix("VmHWM:")?
                .split_whitespace()
                .next()?
                .parse()
                .ok()
        })
        .unwrap_or(0)
}

fn sample_list(samples: &[u128]) -> String {
    samples
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

// Fingerprint public input and output ciphertexts and every public key word.
// No key generation, decryption, or fingerprinting enters either proof timer.
fn instance(evaluator: &Evaluator<F>, statements: &[pbs::Statement<'_, F>]) -> String {
    let mut hash = Sha256::new();
    hash.update(b"hayate/pbs/benchmark/instance/v1");
    let br = evaluator.binary_bootstrap_key().unwrap();
    let ks = evaluator.rlwe_key_switching_key().unwrap();
    for key in br
        .iter()
        .flat_map(|k| [k.c_neg_s_m(), k.c_m()])
        .chain(ks.as_slice().iter())
    {
        hash.update((key.data().len() as u64).to_le_bytes());
        let mut bytes = Vec::new();
        for ciphertext in key.data() {
            bytes.clear();
            for v in ciphertext.a_slice().iter().chain(ciphertext.b_slice()) {
                bytes.extend_from_slice(&v.value().to_le_bytes());
            }
            hash.update(&bytes);
        }
    }
    hash.update(bincode::serde::encode_to_vec(statements, bincode::config::standard()).unwrap());
    format!("{:x}", hash.finalize())
}

struct Timings {
    profile: Duration,
    preprocess: Duration,
    evaluate: Duration,
    prove: Duration,
    stats: pbs::ProverStatistics,
    instance: String,
    setup_bytes: usize,
    verifier_sha256: String,
}

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Option<T> {
    let cfg = bincode::config::standard().with_limit::<67108864>();
    let (proof, used) = bincode::serde::decode_from_slice(bytes, cfg).ok()?;
    (used == bytes.len()).then_some(proof)
}

fn report<T: Serialize + DeserializeOwned>(
    case: &Case,
    timings: Timings,
    statements: &[pbs::Statement<'_, F>],
    proof: T,
    verify: impl Fn(&[pbs::Statement<'_, F>], &T) -> bool,
) {
    let started = Instant::now();
    let mut bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
    let encode = started.elapsed();
    drop(proof);
    let mut wire = Vec::new();
    let mut verified = Vec::new();
    let mut decoded = Vec::new();
    for _ in 0..=case.repeats {
        let start = Instant::now();
        let proof: T = decode(black_box(&bytes)).expect("full canonical proof input");
        let middle = Instant::now();
        assert!(
            verify(black_box(statements), black_box(&proof)),
            "honest proof rejected"
        );
        let end = Instant::now();
        wire.push((end - start).as_nanos());
        decoded.push((middle - start).as_nanos());
        verified.push((end - middle).as_nanos());
    }
    let rss = peak_kib();

    // Negative controls run after timing. Require an altered proof that still
    // decodes, so parsing errors alone cannot satisfy the proof check.
    let proof: T = decode(&bytes).unwrap();
    let proof_sha256 = format!("{:x}", Sha256::digest(&bytes));
    // The first field is the expected profile digest in all three formats.
    bytes[0] ^= 1;
    let other_profile: T = decode(&bytes).expect("profile field");
    assert!(
        !verify(statements, &other_profile),
        "accepted a different profile"
    );
    bytes[0] ^= 1;
    let mut wrong = statements.to_vec();
    wrong[0].output_b += F::new(1);
    assert!(
        !verify(&wrong, &proof),
        "accepted modified output ciphertext"
    );
    bytes.push(0);
    assert!(decode::<T>(&bytes).is_none(), "ignored trailing byte");
    bytes.pop();
    let mut changed = false;
    for i in (bytes.len().saturating_sub(64)..bytes.len()).rev() {
        bytes[i] ^= 1;
        if let Some(bad) = decode::<T>(&bytes) {
            assert!(!verify(statements, &bad), "accepted modified proof");
            changed = true;
        }
        bytes[i] ^= 1;
        if changed {
            break;
        }
    }
    assert!(changed, "could not exercise a decodable proof edit");

    let s = timings.stats;
    println!(
        "PBS backend={} layout={} gates={} seed={} threads={} instance={} profile_ns={} preprocess_ns={} setup_bytes={} evaluate_ns={} prove_ns={} rotation_ns={} ks_ns={} encode_ns={} bytes={} peak_kib={} decode_ns={} verify_ns={} wire_ns={} cache={} verifier_sha256={} proof_sha256={} checks=passed",
        case.backend,
        case.layout,
        case.gates,
        case.seed,
        rayon::current_num_threads(),
        timings.instance,
        timings.profile.as_nanos(),
        timings.preprocess.as_nanos(),
        timings.setup_bytes,
        timings.evaluate.as_nanos(),
        timings.prove.as_nanos(),
        s.role0_opening.as_nanos(),
        s.key_switch.as_nanos(),
        encode.as_nanos(),
        bytes.len(),
        rss,
        sample_list(&decoded),
        sample_list(&verified),
        sample_list(&wire),
        pcs::matrix_weighted::whir::projected::CACHE_LIFTED_ROWS,
        timings.verifier_sha256,
        proof_sha256,
    );
}

fn run<P: CanonicalPcs<F, H>>(
    case: Case,
    cfg: pbs::Config,
    bundle: ProfileParameters<P>,
    profile: Duration,
) where
    P::SingleProof: DeserializeOwned,
    P::BatchProof: DeserializeOwned,
    P::MultiRootProof: DeserializeOwned,
{
    let sk = SecretKeyPack::with_rng(
        *GOLDILOCKS_BINARY_128_BITS_PARAMETERS,
        Prg::from_seed(Block::from([case.seed; 16])),
    );
    let encryptor = Encryptor::new(sk.clone());
    let decryptor = Decryptor::new(sk.clone());
    let evaluator =
        Evaluator::from_public_evaluation_key(Evaluator::new(&sk).public_evaluation_key());
    let start = Instant::now();
    let setup = classical::preprocess_gkr_with_hash::<F, E, H, _, _>(
        &bundle,
        cfg,
        evaluator.binary_bootstrap_key().unwrap(),
        evaluator.rlwe_key_switching_key().unwrap().as_slice(),
        &mut StdRng::seed_from_u64(941),
    )
    .unwrap();
    let preprocess = start.elapsed();
    let expected = setup.verifier();
    let verifier_bytes =
        bincode::serde::encode_to_vec(&expected, bincode::config::standard()).unwrap();
    eprintln!("preprocessing finished in {preprocess:?}");

    let start = Instant::now();
    let mut cases = Vec::new();
    let mut traces = Vec::new();
    for i in 0..case.gates {
        let (x, y) = (i & 1, (i >> 1) & 1);
        let left = encryptor.encrypt(x.as_into());
        let right = encryptor.encrypt(y.as_into());
        let (out, trace) = evaluator.nand(&left, &right);
        let answer: <F as Field>::Value = (1usize - x * y).as_into();
        assert_eq!(decryptor.decrypt_with_noise(&out).0, answer);
        cases.push((left, right, out));
        traces.push(trace);
    }
    let evaluate = start.elapsed();
    let statements: Vec<_> = cases
        .iter()
        .map(|(x, y, out)| pbs::Statement {
            left_a: x.a(),
            left_b: x.b(),
            right_a: y.a(),
            right_b: y.b(),
            output_a: out.a(),
            output_b: out.b(),
        })
        .collect();
    let mut timing = Timings {
        instance: instance(&evaluator, &statements),
        profile,
        preprocess,
        evaluate,
        setup_bytes: verifier_bytes.len(),
        verifier_sha256: format!("{:x}", Sha256::digest(&verifier_bytes)),
        prove: Duration::ZERO,
        stats: pbs::ProverStatistics::default(),
    };
    eprintln!("statement and public keys {}", timing.instance);
    drop((evaluator, encryptor, decryptor, sk));
    let start = Instant::now();
    let mut rng = StdRng::seed_from_u64(951);
    match (case.layout, case.gates) {
        (16, 1) => {
            let proof = classical::prove_v16_with_hash_consuming::<F, E, H, _, _>(
                &bundle,
                &setup,
                &statements[0],
                traces.pop().unwrap(),
                &mut rng,
                &mut timing.stats,
            )
            .unwrap();
            timing.prove = start.elapsed();
            drop(setup);
            report(&case, timing, &statements, proof, |s, p| {
                classical::verify_v16_with_hash::<F, E, H, _>(&bundle, &expected, &s[0], p).is_ok()
            });
        }
        (16, _) => {
            let proof = classical::prove_batch_v16_with_hash_consuming::<F, E, H, _, _>(
                &bundle,
                &setup,
                &statements,
                traces,
                &mut rng,
                &mut timing.stats,
            )
            .unwrap();
            timing.prove = start.elapsed();
            drop(setup);
            report(&case, timing, &statements, proof, |s, p| {
                classical::verify_batch_v16_with_hash::<F, E, H, _>(&bundle, &expected, s, p)
                    .is_ok()
            });
        }
        (17, _) => {
            let proof = classical::prove_v17_with_hash_consuming::<F, E, H, _, _>(
                &bundle,
                &setup,
                &statements,
                traces,
                &mut rng,
                &mut timing.stats,
            )
            .unwrap();
            timing.prove = start.elapsed();
            drop(setup);
            report(&case, timing, &statements, proof, |s, p| {
                classical::verify_v17_with_hash::<F, E, H, _>(&bundle, &expected, s, p).is_ok()
            });
        }
        _ => unreachable!(),
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(
        args.len() == 5 || args.len() == 6,
        "usage: projected_pbs whir|projected 16|17 GATES SEED REPEATS [PUBLIC_WEIGHTS]"
    );
    let case = Case {
        backend: args[0].clone(),
        layout: args[1].parse().unwrap(),
        gates: args[2].parse().unwrap(),
        seed: args[3].parse().unwrap(),
        repeats: args[4].parse().unwrap(),
    };
    assert!(matches!(case.layout, 16 | 17) && (1..=1024).contains(&case.gates));
    assert!(matches!(case.backend.as_str(), "whir" | "projected"));
    assert_eq!(args.len() == 6, case.backend == "projected");
    let _ = rayon::current_num_threads();
    let start = Instant::now();
    let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
    let width = 8;
    let roles = cfg.variables(width).unwrap().map(|num_vars| Role {
        num_vars,
        width,
        queries: 254,
        left_vars: None,
        block_width: None,
    });
    let profile = ClassicalProfile::new_atomic_columns::<F, E>(Specification {
        backend: Backend::Whir,
        roles,
        blowup: 4,
        fragment_vars: None,
    })
    .unwrap()
    .with_hash_suite(HashSuite::Shake256);
    let bundle = profile
        .whir_parameters::<F, E>()
        .unwrap()
        .with_batchfold()
        .unwrap()
        .with_unit_columns()
        .unwrap();
    if case.backend == "projected" {
        let projected = bundle.into_projected(Path::new(&args[5])).unwrap();
        run(case, cfg, projected, start.elapsed());
    } else {
        run(case, cfg, bundle, start.elapsed());
    }
}
