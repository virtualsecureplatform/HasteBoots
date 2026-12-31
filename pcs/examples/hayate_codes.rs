//! Experimental multiplicative-orbit codes from Guruswami & Zheng, §§3.3 and 4.3.
//! The default seed is for reproducible measurements only. The setup command
//! samples fresh projected weights for both recursive profiles.
//! Run with cargo run --release -p pcs --example hayate_codes -- 18 5.
use algebra::{Field, Goldilocks as F, GoldilocksExtension6};
use num_traits::{One, Zero};
use pcs::{
    utils::{
        hash::{Hash, Shake256Hash as H},
        merkle_tree::MerkleTree,
    },
    whir::{Parameters, fft_bit_reversed_ntt},
};
use rand::{SeedableRng, rngs::StdRng};
use rayon::prelude::*;
use std::{hint::black_box, time::Instant};

include!("../src/projected/code.rs");

fn leaf(i: usize, x: F) -> <H as Hash>::Output {
    let mut h = H::new();
    h.update_hash_value(b"Hayate/experimental-code-symbol/v1");
    h.update_hash_value(&(i as u64).to_le_bytes());
    h.update_hash_value(&x.value().to_le_bytes());
    h.output_reset()
}

fn authenticate(word: &[F]) {
    let leaves: Vec<_> = word
        .par_iter()
        .enumerate()
        .map(|(i, &x)| leaf(i, x))
        .collect();
    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);
    let indices = [0, 1, word.len() / 2, word.len() - 1];
    let proof = tree.query_multi(&indices);
    let mut got = indices.map(|i| leaf(i, word[i]));
    assert!(MerkleTree::<H>::check_multi(
        &tree.root, tree.depth, &indices, &got, &proof
    ));
    got[0] = leaf(0, word[0] + F::one());
    assert!(!MerkleTree::<H>::check_multi(
        &tree.root, tree.depth, &indices, &got, &proof
    ));
}

#[path = "hayate_codes/opening.rs"]
mod opening;
#[path = "hayate_codes/reduction.rs"]
mod reduction;

fn main() {
    let command = std::env::args().nth(1);
    if command.as_deref() == Some("setup") {
        let mut args = std::env::args_os().skip(2);
        let out = args.next().expect("expected a new setup path");
        assert!(args.next().is_none());
        return reduction::setup::create(out.as_ref()).expect("failed to create public weights");
    }
    #[cfg(feature = "hash-audit")]
    if command.as_deref() == Some("receipt") {
        return reduction::receipt::run();
    }
    if matches!(command.as_deref(), Some("compare" | "compare-chunked")) {
        return reduction::bench::run(
            std::env::args().nth(2).map_or(5, |n| n.parse().unwrap()),
            command.as_deref() == Some("compare-chunked"),
        );
    }
    if command.as_deref() == Some("recursive") {
        let mut args = std::env::args_os().skip(2);
        let lift = match args.next().as_deref().and_then(|s| s.to_str()) {
            Some("rotation") => true,
            Some("switching") => false,
            _ => panic!("expected rotation or switching"),
        };
        let weights = args.next();
        assert!(args.next().is_none());
        return reduction::run(lift, weights.as_deref().map(std::path::Path::new));
    }
    if std::env::args().nth(1).as_deref() == Some("open") {
        return opening::run(std::env::args().nth(2).map_or(11, |x| x.parse().unwrap()));
    }
    let args: Vec<_> = std::env::args().collect();
    let bits = args.get(1).map_or(11, |x| x.parse::<usize>().unwrap());
    let trials = args.get(2).map_or(5, |x| x.parse::<usize>().unwrap());
    assert!((6..=18).contains(&bits) && trials > 0);
    let k = 1 << bits;
    let mut rng = StdRng::seed_from_u64(0x507253);
    let message: Vec<_> = (0..k).map(|_| F::random(&mut rng)).collect();
    println!("code,k,n,weight_bytes,median_encode_us");
    for (name, b, kind) in [
        ("rs", 4, Variant::Rs),
        ("rs", 16, Variant::Rs),
        ("prs8", 4, Variant::Projected { width: 8 }),
        ("prs16", 4, Variant::Projected { width: 16 }),
        ("ars16", 4, Variant::Augmented { step: 16 }),
    ] {
        let plan = Plan::new(k, b, kind, &mut rng);
        let word = plan.encode(&message);
        authenticate(&word);
        if !matches!(plan.kind, Variant::Augmented { .. }) {
            let point: Vec<_> = (0..bits).map(|_| F::random(&mut rng)).collect();
            black_box(plan.generator_mle(plan.n - 1, &point));
        }
        let mut times = Vec::new();
        for _ in 0..trials {
            let start = Instant::now();
            let actual = plan.encode(black_box(&message));
            times.push(start.elapsed().as_micros());
            assert_eq!(word, actual);
        }
        times.sort_unstable();
        println!(
            "{name},{k},{},{},{}",
            plan.n,
            plan.weights.len() * 8,
            times[trials / 2]
        );
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    fn direct(coeff: &[F], x: F) -> F {
        coeff.iter().rev().fold(F::zero(), |a, &c| a * x + c)
    }

    #[test]
    fn projected_matches_direct_windows_and_multilinear_row() {
        let mut rng = StdRng::seed_from_u64(1);
        let k = 64;
        for w in [1, 8, 16, 63] {
            let plan = Plan::new(k, 4, Variant::Projected { width: w }, &mut rng);
            let m: Vec<_> = (0..k).map(|_| F::random(&mut rng)).collect();
            let word = plan.encode(&m);
            let point: Vec<_> = (0..6).map(|_| F::random(&mut rng)).collect();
            let eq: Vec<_> = (0..k)
                .map(|i| {
                    point
                        .iter()
                        .enumerate()
                        .map(|(j, &z)| if (i >> j) & 1 == 1 { z } else { F::one() - z })
                        .fold(F::one(), |a, b| a * b)
                })
                .collect();
            let mle = plan.encode(&eq);
            let orbit: Vec<_> = (0..plan.n)
                .map(|i| direct(&m, power(plan.root, i)))
                .collect();
            for j in 0..plan.n {
                let mut want = orbit[j];
                for u in 1..w {
                    want += plan.weights[j * (w - 1) + u - 1] * orbit[(j + u) % plan.n];
                }
                assert_eq!(word[j], want);
                assert_eq!(mle[j], plan.generator_mle(j, &point));
            }
            authenticate(&word);
        }
    }

    #[test]
    fn reserved_slots_match_full_polynomial() {
        let mut rng = StdRng::seed_from_u64(2);
        for d in [3, 8, 16, 29] {
            let plan = Plan::new(64, 4, Variant::Augmented { step: d }, &mut rng);
            let m: Vec<_> = (0..plan.k).map(|_| F::random(&mut rng)).collect();
            let (h, b) = plan.reserved(d);
            let mut coeff = m.clone();
            for j in 0..h {
                coeff.insert(j * b, F::zero());
            }
            let evals: Vec<_> = (0..plan.n)
                .map(|i| direct(&coeff, power(plan.root, i)))
                .collect();
            for j in 0..h {
                for u in 0..2 * d {
                    coeff[j * b] += plan.weights[j * 2 * d + u] * evals[(j * d + u) % plan.n];
                }
            }
            let word = plan.encode(&m);
            for (j, &x) in word.iter().enumerate() {
                assert_eq!(x, direct(&coeff, power(plan.root, j)));
            }
            authenticate(&word);
        }
    }

    #[test]
    fn folding_commutes_with_encoding() {
        let mut rng = StdRng::seed_from_u64(3);
        for variant in [
            Variant::Rs,
            Variant::Projected { width: 16 },
            Variant::Augmented { step: 16 },
        ] {
            let plan = Plan::new(64, 4, variant, &mut rng);
            let mut row = || (0..plan.k).map(|_| F::random(&mut rng)).collect::<Vec<_>>();
            let a = row();
            let b = row();
            for z in [F::zero(), F::one(), F::random(&mut rng)] {
                let fold = |x: &[F], y: &[F]| {
                    x.iter()
                        .zip(y)
                        .map(|(&u, &v)| u + z * (v - u))
                        .collect::<Vec<_>>()
                };
                assert_eq!(
                    plan.encode(&fold(&a, &b)),
                    fold(&plan.encode(&a), &plan.encode(&b))
                );
            }
        }
    }
}
