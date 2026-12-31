//! Matched full-size NAND bootstraps. The only protocol choice made by the
//! benchmark is the code used for the two BatchFold authentication steps.
//! The fixed seeds are public test fixtures and must not be used for keys.
use algebra::{
    AsInto, Field, Goldilocks as F, GoldilocksExtension6 as E,
    utils::{Block, Prg},
};
use fhe_core::{LWECiphertext, SecretKeyPack};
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
use trace::pbs_trace::PBSTrace;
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
    proofs_per_key: usize,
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

struct Fixture {
    encryptor: Encryptor<F>,
    decryptor: Decryptor<F>,
    evaluator: Evaluator<F>,
}

type Gate = (LWECiphertext<F>, LWECiphertext<F>, LWECiphertext<F>);
struct Batch(Vec<Gate>);

impl Fixture {
    fn evaluate(&self, gates: usize, index: usize) -> (Batch, Vec<PBSTrace<F>>) {
        let mut ciphertexts = Vec::new();
        let mut traces = Vec::new();
        for i in 0..gates {
            // Walk the full truth table without resetting the encryption stream.
            let n = (index % 4 * gates + i) % 4;
            let (x, y) = (n & 1, n >> 1);
            let left = self.encryptor.encrypt(x.as_into());
            let right = self.encryptor.encrypt(y.as_into());
            let (out, trace) = self.evaluator.nand(&left, &right);
            let answer: <F as Field>::Value = (1usize - x * y).as_into();
            assert_eq!(self.decryptor.decrypt_with_noise(&out).0, answer);
            ciphertexts.push((left, right, out));
            traces.push(trace);
        }
        (Batch(ciphertexts), traces)
    }
}

impl Batch {
    fn statements(&self) -> Vec<pbs::Statement<'_, F>> {
        self.0
            .iter()
            .map(|(x, y, out)| pbs::Statement {
                left_a: x.a(),
                left_b: x.b(),
                right_a: y.a(),
                right_b: y.b(),
                output_a: out.a(),
                output_b: out.b(),
            })
            .collect()
    }
}

struct Record {
    batch: Batch,
    bytes: Vec<u8>,
    evaluate: Duration,
    prove: Duration,
    encode: Duration,
    stats: pbs::ProverStatistics,
    instance: String,
    decoded: Vec<u128>,
    verified: Vec<u128>,
    wire: Vec<u128>,
    through: Duration,
}

struct Experiment<S> {
    case: Case,
    fixture: Fixture,
    setup: S,
    profile: Duration,
    preprocess: Duration,
    verifier_bytes: Vec<u8>,
}

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Option<T> {
    let cfg = bincode::config::standard().with_limit::<67108864>();
    let (proof, used) = bincode::serde::decode_from_slice(bytes, cfg).ok()?;
    (used == bytes.len()).then_some(proof)
}

fn controls<T: DeserializeOwned>(
    bytes: &mut Vec<u8>,
    statements: &[pbs::Statement<'_, F>],
    verify: &impl Fn(&[pbs::Statement<'_, F>], &T) -> bool,
) -> String {
    // Negative controls run after timing. Require an altered proof that still
    // decodes, so parsing errors alone cannot satisfy the proof check.
    let proof: T = decode(bytes).unwrap();
    let proof_sha256 = format!("{:x}", Sha256::digest(bytes.as_slice()));
    // The first field is the expected profile digest in all three formats.
    bytes[0] ^= 1;
    let other_profile: T = decode(bytes).expect("profile field");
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
    assert!(decode::<T>(bytes).is_none(), "ignored trailing byte");
    bytes.pop();
    let mut changed = false;
    for i in (bytes.len().saturating_sub(64)..bytes.len()).rev() {
        bytes[i] ^= 1;
        if let Some(bad) = decode::<T>(bytes) {
            assert!(!verify(statements, &bad), "accepted modified proof");
            changed = true;
        }
        bytes[i] ^= 1;
        if changed {
            break;
        }
    }
    assert!(changed, "could not exercise a decodable proof edit");

    proof_sha256
}

impl<S> Experiment<S> {
    fn measure<T: Serialize + DeserializeOwned>(
        self,
        prove_batch: impl Fn(
            &S,
            &[pbs::Statement<'_, F>],
            Vec<PBSTrace<F>>,
            &mut StdRng,
            &mut pbs::ProverStatistics,
        ) -> T,
        verify: impl Fn(&[pbs::Statement<'_, F>], &T) -> bool,
    ) {
        let Self {
            case,
            fixture,
            setup,
            profile,
            preprocess,
            verifier_bytes,
        } = self;
        let verifier_sha256 = format!("{:x}", Sha256::digest(&verifier_bytes));
        let mut fixture = Some(fixture);
        let mut setup = Some(setup);
        let mut rng = StdRng::seed_from_u64(951);
        let mut records = Vec::new();
        // Release the fixture and prover state as soon as their last use
        // completes, including in the default single-proof measurement.
        for index in 0..case.proofs_per_key {
            let last = index + 1 == case.proofs_per_key;
            let start = Instant::now();
            let (batch, traces) = fixture.as_ref().unwrap().evaluate(case.gates, index);
            let evaluate = start.elapsed();
            let statements = batch.statements();
            let instance = instance(&fixture.as_ref().unwrap().evaluator, &statements);
            eprintln!("statement {} and public keys {instance}", index + 1);
            if last {
                drop(fixture.take());
            }

            let mut stats = pbs::ProverStatistics::default();
            let start = Instant::now();
            let proof = prove_batch(
                setup.as_ref().unwrap(),
                &statements,
                traces,
                &mut rng,
                &mut stats,
            );
            let prove = start.elapsed();
            if last {
                drop(setup.take());
            }
            let start = Instant::now();
            let bytes = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
            let encode = start.elapsed();
            records.push(Record {
                batch,
                bytes,
                evaluate,
                prove,
                encode,
                stats,
                instance,
                decoded: Vec::new(),
                verified: Vec::new(),
                wire: Vec::new(),
                through: Duration::ZERO,
            });
        }
        // The verifier sees all fresh proofs in order before any repeat checks.
        // Retain only the public batches, encoded proofs and measurement data.
        let start_pass = Instant::now();
        for pass in 0..=case.repeats {
            for r in &mut records {
                let statements = r.batch.statements();
                let start = Instant::now();
                let proof: T = decode(black_box(&r.bytes)).expect("full canonical proof input");
                let middle = Instant::now();
                assert!(
                    verify(black_box(&statements), black_box(&proof)),
                    "honest proof rejected"
                );
                let end = Instant::now();
                drop((proof, statements));
                r.wire.push((end - start).as_nanos());
                r.decoded.push((middle - start).as_nanos());
                r.verified.push((end - middle).as_nanos());
                if pass == 0 {
                    r.through = start_pass.elapsed();
                }
            }
        }

        let rss = peak_kib();
        for (index, mut r) in records.into_iter().enumerate() {
            let proof_sha256 = controls(&mut r.bytes, &r.batch.statements(), &verify);
            let extra = if case.proofs_per_key > 1 {
                format!(
                    " proof_index={} proofs_per_key={} through_ns={}",
                    index + 1,
                    case.proofs_per_key,
                    r.through.as_nanos()
                )
            } else {
                String::new()
            };
            println!(
                "PBS backend={} layout={} gates={} seed={} threads={} instance={} profile_ns={} preprocess_ns={} setup_bytes={} evaluate_ns={} prove_ns={} rotation_ns={} ks_ns={} encode_ns={} bytes={} peak_kib={} decode_ns={} verify_ns={} wire_ns={} cache={} verifier_sha256={} proof_sha256={} checks=passed{}",
                case.backend,
                case.layout,
                case.gates,
                case.seed,
                rayon::current_num_threads(),
                r.instance,
                profile.as_nanos(),
                preprocess.as_nanos(),
                verifier_bytes.len(),
                r.evaluate.as_nanos(),
                r.prove.as_nanos(),
                r.stats.role0_opening.as_nanos(),
                r.stats.key_switch.as_nanos(),
                r.encode.as_nanos(),
                r.bytes.len(),
                rss,
                sample_list(&r.decoded),
                sample_list(&r.verified),
                sample_list(&r.wire),
                pcs::matrix_weighted::whir::projected::CACHE_LIFTED_ROWS,
                verifier_sha256,
                proof_sha256,
                extra,
            );
        }
    }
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

    drop(sk);
    let experiment = Experiment {
        case,
        fixture: Fixture {
            evaluator,
            encryptor,
            decryptor,
        },
        setup,
        profile,
        preprocess,
        verifier_bytes,
    };
    match (experiment.case.layout, experiment.case.gates) {
        (16, 1) => experiment.measure(
            |s, statements, mut traces, rng, stats| {
                classical::prove_v16_with_hash_consuming::<F, E, H, _, _>(
                    &bundle,
                    s,
                    &statements[0],
                    traces.pop().unwrap(),
                    rng,
                    stats,
                )
                .unwrap()
            },
            |s, p| {
                classical::verify_v16_with_hash::<F, E, H, _>(&bundle, &expected, &s[0], p).is_ok()
            },
        ),
        (16, _) => experiment.measure(
            |s, statements, traces, rng, stats| {
                classical::prove_batch_v16_with_hash_consuming::<F, E, H, _, _>(
                    &bundle, s, statements, traces, rng, stats,
                )
                .unwrap()
            },
            |s, p| {
                classical::verify_batch_v16_with_hash::<F, E, H, _>(&bundle, &expected, s, p)
                    .is_ok()
            },
        ),
        (17, _) => experiment.measure(
            |s, statements, traces, rng, stats| {
                classical::prove_v17_with_hash_consuming::<F, E, H, _, _>(
                    &bundle, s, statements, traces, rng, stats,
                )
                .unwrap()
            },
            |s, p| classical::verify_v17_with_hash::<F, E, H, _>(&bundle, &expected, s, p).is_ok(),
        ),
        _ => unreachable!(),
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (args, proofs_per_key) = match args.as_slice() {
        [args @ .., flag, count] if flag == "--proofs-per-key" => {
            (args, count.parse::<usize>().unwrap())
        }
        args => (args, 1),
    };
    assert!(proofs_per_key > 0);
    assert!(
        args.len() == 5 || args.len() == 6,
        "usage: projected_pbs whir|projected 16|17 GATES SEED REPEATS [PUBLIC_WEIGHTS] [--proofs-per-key N]"
    );
    let case = Case {
        backend: args[0].clone(),
        layout: args[1].parse().unwrap(),
        gates: args[2].parse().unwrap(),
        seed: args[3].parse().unwrap(),
        repeats: args[4].parse().unwrap(),
        proofs_per_key,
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
