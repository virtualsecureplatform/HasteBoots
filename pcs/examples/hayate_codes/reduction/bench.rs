//! Matched weighted row openings against the original B4 degree-six schedules.
//! Exclude generating the input, computing the public targets, and serialization
//! from both timings. Verify a decoded proof in each case.
use super::*;
use helper::Transcript;
use pcs::whir::{self, LiftParameters, Parameters};
use serde::de::DeserializeOwned;

fn decode<T: Serialize + DeserializeOwned>(proof: &T) -> (T, usize) {
    let cfg = bincode::config::standard();
    let bytes = bincode::serde::encode_to_vec(proof, cfg).unwrap();
    let (decoded, read) = bincode::serde::decode_from_slice(&bytes, cfg).unwrap();
    assert_eq!(read, bytes.len());
    (decoded, read)
}

fn baseline_fold(weights: &[E], zs: &[E]) -> Result<Vec<E>, whir::Error> {
    let mut a = weights.to_vec();
    for &z in zs {
        fold_rows(&mut a, 1, z);
    }
    Ok(a)
}

struct Data {
    m: Vec<F>,
    weights: Vec<E>,
    claims: Vec<E>,
}

impl Data {
    fn new(lift: bool, seed: u64) -> Self {
        let mut rng = StdRng::seed_from_u64(seed);
        let k = if lift { 1 << 18 } else { 1 << 11 };
        let rows = if lift { 8 } else { 1 };
        let m: Vec<_> = (0..k * rows).map(|_| F::random(&mut rng)).collect();
        let weights: Vec<_> = (0..k).map(|_| E::random(&mut rng)).collect();
        let claims = m
            .chunks_exact(k)
            .map(|r| E::dot_base(&weights, r))
            .collect();
        Self { m, weights, claims }
    }
}

struct Stats {
    commit: u128,
    prove: u128,
    verify: u128,
    bytes: usize,
}

fn plain(data: &Data, p: &Parameters<F, E>) -> Stats {
    let input = vec![data.m.clone()];
    let now = Instant::now();
    let (roots, states) = whir::commit_group::<F, E, H>(p, input).unwrap();
    let commit = now.elapsed().as_micros();
    let now = Instant::now();
    let proof = whir::prove_shared_multi_root::<F, E, H>(
        p,
        &mut Transcript::new(),
        &[&states[0]],
        data.weights.clone(),
        &data.claims,
    )
    .unwrap();
    let prove = now.elapsed().as_micros();
    let (decoded, bytes) = decode(&proof);
    let now = Instant::now();
    whir::verify_shared_multi_root::<F, E, H, _>(
        p,
        &mut Transcript::new(),
        &roots,
        &data.claims,
        &decoded,
        |z| baseline_fold(&data.weights, z),
    )
    .unwrap();
    Stats {
        commit,
        prove,
        verify: now.elapsed().as_micros(),
        bytes,
    }
}

fn lifted(data: &Data, p: &LiftParameters<F, E>) -> Stats {
    let input = vec![data.m.clone()];
    let claims = [data.claims.clone()];
    let now = Instant::now();
    let (roots, states) = whir::lift_commit_group::<F, E, H>(p, input).unwrap();
    let commit = now.elapsed().as_micros();
    let now = Instant::now();
    let proof = whir::lift_prove_multi_root::<F, E, H>(
        p,
        &mut Transcript::new(),
        &[&states[0]],
        data.weights.clone(),
        &claims,
    )
    .unwrap();
    let prove = now.elapsed().as_micros();
    let (decoded, bytes) = decode(&proof);
    let now = Instant::now();
    whir::lift_verify_multi_root::<F, E, H, _>(
        p,
        &mut Transcript::new(),
        &roots,
        &claims,
        &decoded,
        |z| baseline_fold(&data.weights, z),
    )
    .unwrap();
    Stats {
        commit,
        prove,
        verify: now.elapsed().as_micros(),
        bytes,
    }
}

fn projected(data: &Data, setup: &Setup, mode: Binding) -> (Stats, u128, u128) {
    let now = Instant::now();
    let oracle = Oracle::base(&setup.stages[0], &data.m);
    let commit = now.elapsed().as_micros();
    let root = oracle.tree.root;
    let now = Instant::now();
    let proof = prove(
        setup,
        oracle,
        &data.m,
        &mode.prepare(&data.weights),
        &data.claims,
    );
    let prove = now.elapsed().as_micros();
    let (decoded, bytes) = {
        let buf = bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap();
        let decoded = reader::decode(&buf).expect("invalid projected proof");
        (decoded, buf.len())
    };
    let now = Instant::now();
    // Charge fresh preparation independently on both sides. Time a
    // second verification with the same locally prepared weights.
    let prepared = mode.prepare(&data.weights);
    let prep = now.elapsed().as_micros();
    assert!(verify(setup, &root, &prepared, &data.claims, &decoded));
    let verify_us = now.elapsed().as_micros();
    let reuse = if matches!(mode, Binding::Chunked) {
        let now = Instant::now();
        assert!(verify(setup, &root, &prepared, &data.claims, &decoded));
        now.elapsed().as_micros()
    } else {
        0
    };
    (
        Stats {
            commit,
            prove,
            verify: verify_us,
            bytes,
        },
        prep,
        reuse,
    )
}

pub(crate) fn run(trials: usize, chunked: bool) {
    assert!(trials > 0);
    let extra = if chunked {
        ",prepare_us,reuse_verify_us"
    } else {
        ""
    };
    let mode = if chunked {
        Binding::Chunked
    } else {
        Binding::Direct
    };
    println!(
        "role,seed,method,threads,setup_us,weight_bytes,commit_us,prove_us,verify_us,proof_bytes{extra}"
    );
    for lift in [false, true] {
        let role = if lift { "rotation" } else { "switching" };
        let now = Instant::now();
        let plain_p = Parameters::<F, E>::with_first_folding(11, 4, 254, 0, 3, 6).unwrap();
        let plain_setup = now.elapsed().as_micros();
        let now = Instant::now();
        let lift_p = LiftParameters::<F, E>::new(21, 3, 4, 254)
            .unwrap()
            .with_unit_columns()
            .unwrap();
        let lift_setup = now.elapsed().as_micros();
        assert_eq!(plain_p.queries, [254, 254, 140]);
        assert_eq!(lift_p.inner.queries, [254, 254, 140, 94]);
        let now = Instant::now();
        let setup = Setup::new(lift);
        let setup_us = now.elapsed().as_micros();
        let memory: usize = setup.stages.iter().map(|s| s.plan.weights.len() * 8).sum();
        for trial in 0..=trials {
            let seed = 469 + trial as u64;
            let data = Data::new(lift, seed);
            // Trial zero warms both paths. Alternate order on measured trials.
            for prs in [trial % 2 == 0, trial % 2 != 0] {
                let mut times = None;
                let (name, setup_time, weight_bytes, s) = if prs {
                    let (stats, prep, reuse) = projected(&data, &setup, mode);
                    let name = if chunked { "projected-v2" } else { "projected" };
                    times = Some((prep, reuse));
                    (name, setup_us, memory, stats)
                } else if lift {
                    ("liftwhir", lift_setup, 0, lifted(&data, &lift_p))
                } else {
                    ("whir", plain_setup, 0, plain(&data, &plain_p))
                };
                if trial != 0 {
                    let costs = match (chunked, times) {
                        (false, _) => String::new(),
                        (true, None) => ",,".to_string(),
                        (true, Some((prep, reuse))) => format!(",{prep},{reuse}"),
                    };
                    println!(
                        "{role},{seed},{name},{},{setup_time},{weight_bytes},{},{},{},{}{costs}",
                        rayon::current_num_threads(),
                        s.commit,
                        s.prove,
                        s.verify,
                        s.bytes
                    );
                }
            }
        }
    }
}
