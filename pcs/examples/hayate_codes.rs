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

fn power(mut x: F, mut i: usize) -> F {
    let mut a = F::one();
    while i > 0 {
        if i & 1 != 0 {
            a *= x;
        }
        x *= x;
        i >>= 1;
    }
    a
}

// WHIR emits bit-reversed evaluations. Window indices are orbit exponents.
fn orbit(coeff: &[F], n: usize, root: F) -> Vec<F> {
    let raw = fft_bit_reversed_ntt(coeff, n, root);
    let shift = usize::BITS - n.ilog2();
    (0..n)
        .into_par_iter()
        .map(|i| raw[i.reverse_bits() >> shift])
        .collect()
}

enum Variant {
    Rs,
    Projected { width: usize },
    Augmented { step: usize },
}

struct Plan {
    k: usize,
    n: usize,
    root: F,
    kind: Variant,
    weights: Vec<F>,
}

impl Plan {
    fn new(k: usize, blowup: usize, kind: Variant, rng: &mut StdRng) -> Self {
        Self::with_weights(k, blowup, kind, &mut || F::random(rng))
    }

    fn with_weights(k: usize, blowup: usize, kind: Variant, next: &mut impl FnMut() -> F) -> Self {
        assert!(k.is_power_of_two() && k >= 32);
        let params =
            Parameters::<F, GoldilocksExtension6>::new(k.ilog2() as usize, blowup, 1).unwrap();
        let n = k * blowup;
        let count = match kind {
            Variant::Rs => 0,
            Variant::Projected { width: w } => {
                assert!((1..k).contains(&w));
                n * (w - 1)
            }
            Variant::Augmented { step: d } => {
                assert!((2..k).contains(&d) && k * d + n < n * d);
                (n - 1) / d * 2 * d
            }
        };
        Self {
            k,
            n,
            root: params.domain_root,
            kind,
            weights: std::iter::repeat_with(next).take(count).collect(),
        }
    }

    // Fixed leading coefficient one for PRS. Every ARS coefficient is random.
    fn window(&self, row: usize) -> (usize, &[F], bool) {
        let (start, len, unit) = match self.kind {
            Variant::Rs => (row, 0, true),
            Variant::Projected { width: w } => (row, w - 1, true),
            Variant::Augmented { step: d } => (row * d, 2 * d, false),
        };
        (start, &self.weights[row * len..(row + 1) * len], unit)
    }

    fn apply(&self, row: usize, eval: impl Fn(usize) -> F) -> F {
        let (start, weights, unit) = self.window(row);
        let mut value = if unit { eval(start) } else { F::zero() };
        for (j, &weight) in weights.iter().enumerate() {
            value += weight * eval((start + usize::from(unit) + j) & (self.n - 1));
        }
        value
    }

    // Largest power-of-two spacing b with (h-1)b < k+h.
    fn reserved(&self, d: usize) -> (usize, usize) {
        let h = (self.n - 1) / d;
        let mut b = 1;
        while b < self.n && (h - 1) * 2 * b < self.k + h {
            b *= 2;
        }
        (h, b)
    }

    fn encode(&self, m: &[F]) -> Vec<F> {
        assert_eq!(m.len(), self.k);
        let n = self.n;
        match self.kind {
            Variant::Rs => orbit(m, n, self.root),
            Variant::Projected { .. } => {
                let e = orbit(m, n, self.root);
                (0..n)
                    .into_par_iter()
                    .map(|i| self.apply(i, |j| e[j]))
                    .collect()
            }
            Variant::Augmented { step: d } => {
                let (h, b) = self.reserved(d);
                let mut coeff = vec![F::zero(); self.k + h];
                let slots = (0..coeff.len()).filter(|&i| !(i % b == 0 && i / b < h));
                for (&x, i) in m.iter().zip(slots) {
                    coeff[i] = x;
                }
                let mut e = orbit(&coeff, n, self.root);
                let checks: Vec<_> = (0..h)
                    .into_par_iter()
                    .map(|j| self.apply(j, |i| e[i]))
                    .collect();
                let short = orbit(&checks, n / b, power(self.root, b));
                e.par_iter_mut()
                    .enumerate()
                    .for_each(|(i, x)| *x += short[i % (n / b)]);
                e
            }
        }
    }

    // MLE of generator row j for PRS/RS in the monomial basis. Least
    // significant bit first. This costs O(width log k), independent of n.
    fn generator_mle(&self, j: usize, point: &[F]) -> F {
        assert!(j < self.n && !matches!(self.kind, Variant::Augmented { .. }));
        assert_eq!(point.len(), self.k.ilog2() as usize);
        self.apply(j, |i| {
            let mut x = power(self.root, i);
            let mut product = F::one();
            for &z in point {
                product *= F::one() + z * (x - F::one());
                x *= x;
            }
            product
        })
    }
}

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
