//! Standalone comparison of the previous streamed histogram and the grouped
//! producer. Compile with rustc --edition 2024 -O -C target-cpu=x86-64-v3.
//! Both kernels receive identical synthetic words and preinitialized rows.
//! Trace generation and equality checks are outside the timed region.

#[allow(dead_code)]
#[path = "../pcs/src/v13/kernel.rs"]
mod kernel;
use std::hint::black_box;

struct Trace {
    steps: Vec<[Vec<u64>; 2]>,
    nonce: Vec<u64>,
}

impl kernel::LookupTrace for Trace {
    fn delta(&self, r: usize, h: usize, j: usize) -> u64 {
        self.steps[r][h][j]
    }
    fn mask(&self, j: usize) -> u64 {
        self.nonce[j]
    }
}

type Row = [u64; 32768];

// Reproduce the former two-pass block reuse schedule with the same
// address and field arithmetic kernels as the grouped implementation.
#[inline(never)]
fn streamed(t: &Trace, r: &mut Row, s: &mut Row) {
    let mut bins = [0u16; 9216];
    for step in &t.steps {
        for half in step {
            for (block, &x) in bins.chunks_exact_mut(9).zip(half) {
                for (level, a) in block.iter_mut().enumerate() {
                    *a = kernel::rotation_address(x, level).unwrap()
                }
            }
            for _ in 0..2 {
                assert!(kernel::histogram_batch(r, 1534, &bins));
            }
        }
    }
    for block in bins.chunks_exact_mut(9) {
        for (level, a) in block.iter_mut().enumerate() {
            *a = kernel::rotation_address(0, level).unwrap()
        }
    }
    for _ in 728..1024 {
        for _ in 0..4 {
            assert!(kernel::histogram_batch(r, 1534, &bins))
        }
    }
    let mut keys = [0u16; 13312];
    for (block, &x) in keys.chunks_exact_mut(13).zip(&t.nonce) {
        for (level, a) in block.iter_mut().enumerate() {
            *a = kernel::switching_address(x, level).unwrap()
        }
    }
    for _ in 0..2 {
        assert!(kernel::histogram_batch(s, 255, &keys));
    }
}

#[inline(never)]
fn grouped(t: &Trace, r: &mut Row, s: &mut Row) {
    assert!(kernel::lookup_histogram(t, true, r));
    assert!(kernel::lookup_histogram(t, false, s));
}

fn main() {
    let mut seed = 73u64;
    let mut words = || {
        (0..1024)
            .map(|_| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                seed % 18446744069414584321
            })
            .collect()
    };
    let trace = Trace {
        steps: (0..728).map(|_| [words(), words()]).collect(),
        nonce: words(),
    };
    let mut times = [Vec::new(), Vec::new()];
    // Accumulate into retained rows to exercise field wraparound.
    let mut rows = [([18446744069414584320u64; 32768], [1; 32768]); 2];
    // One warmup followed by 13 measurements, alternating order.
    for iter in 0..14 {
        for idx in [iter % 2, 1 - iter % 2] {
            let (r, s) = &mut rows[idx];
            let start = std::time::Instant::now();
            (if idx == 0 { streamed } else { grouped })(black_box(&trace), r, s);
            let ms = start.elapsed().as_secs_f64() * 1000.;
            if iter > 0 {
                times[idx].push(ms)
            }
        }
        assert!(rows[0] == rows[1]);
    }
    for (name, v) in ["streamed", "grouped"].into_iter().zip(&mut times) {
        v.sort_by(f64::total_cmp);
        println!(
            "{name} median {:.3} ms, range {:.3}..{:.3}",
            v[6], v[0], v[12]
        );
    }
}
