//! Registered VEIL data, sampled once and shared with the other computations of a job.

use super::fold::{self, Auxiliary};
use super::kernel::{VeilPlan, VeilSource, VeilWords};
use super::rows::StageTrace;
use algebra::{AbstractExtensionField, Field, Goldilocks as F, GoldilocksExtension4 as K};

/// Field samples needed at the end of the two registered row folds.
/// The other private streams belong to the surrounding prover. Use a fresh
/// job per proof. Reuse within that proof keeps stage masking and VEIL in sync.
pub struct VeilJob {
    /// Stream zero, also used for masking the stage values.
    pub auxiliary: Box<Auxiliary>,
    /// Stream four, in coefficient order with four coordinates each.
    pub rotation: Box<[u64; 912]>,
    /// Stream six, in coefficient order with four coordinates each.
    pub switching: Box<[u64; 912]>,
    /// Stream seven, 25 rows of 228 base-field coefficients.
    pub rows: Box<[u64; 5700]>,
}

impl VeilJob {
    /// Abort the entire job on exhaustion of any private stream.
    pub fn sample<R: rand::CryptoRng>(rng: &mut R) -> Option<Self> {
        Some(Self {
            auxiliary: super::rows::sample_private(rng)?,
            rotation: super::rows::sample_private(rng)?,
            switching: super::rows::sample_private(rng)?,
            rows: super::rows::sample_private(rng)?,
        })
    }

    /// Start both registered plans using these same samples.
    pub fn stages(&self, trace: &StageTrace<'_>) -> (VeilPlan<Bank<'_>>, VeilPlan<Bank<'_>>) {
        let (left, right) = trace.registered_stages(&self.auxiliary);
        (
            VeilPlan::new(left, self.bank(true)).expect("fresh rotation stage"),
            VeilPlan::new(right, self.bank(false)).expect("fresh switching stage"),
        )
    }

    fn bank(&self, rotation: bool) -> Bank<'_> {
        Bank {
            job: self,
            rotation,
        }
    }
}

/// A source tied to the sampled memory and the installed bank.
pub struct Bank<'a> {
    job: &'a VeilJob,
    rotation: bool,
}

fn quartic(words: &[u64]) -> K {
    K::from_base_fn(|i| F::new(words[i]))
}

fn canonical(x: K) -> fold::Cell {
    std::array::from_fn(|i| x.as_base_slice()[i].value())
}

fn bank_words<const N: usize>(
    draws: &[Vec<u64>],
    memory: &Auxiliary,
    offset: usize,
    tail: &[u64; 912],
    rows: Option<&[u64; 5700]>,
) -> VeilWords {
    // Beta has exponent zero for the single registered stage.
    let weights: [fold::Cell; N] =
        std::array::from_fn(|i| std::array::from_fn(|j| draws[i + 2][j]));
    let gamma = quartic(&draws[0]);
    // Sum each column before Horner evaluation, so only three quartic
    // multiplications are needed, regardless of the number of rows.
    let column = |j| {
        quartic(&fold::weighted_column(
            [0; 4],
            &weights,
            memory,
            4,
            offset + j,
        ))
    };
    let poly = ((column(3) * gamma + column(2)) * gamma + column(1)) * gamma + column(0);
    let otp = quartic(&memory[offset + 4 * N..]) + poly;
    let coeff = tail.chunks_exact(4).enumerate().map(|(k, words)| {
        let acc = [words[0], words[1], words[2], words[3]];
        let cell = match rows {
            None => acc,
            Some(r) => fold::weighted_column(acc, &weights, r, 228, k),
        };
        cell.map(|x| F::new(x).value())
    });
    VeilWords::new(canonical(otp), coeff.collect()).expect("228 quartic coefficients")
}

impl VeilSource for Bank<'_> {
    /// Called by scalar replay after gamma, beta and all row challenges.
    ///
    /// # Panics
    /// Direct callers must supply the complete history with four words per draw.
    /// Missing rows or short field elements may panic.
    fn finish(&self, draws: &[Vec<u64>]) -> VeilWords {
        let job = self.job;
        if self.rotation {
            bank_words::<186>(draws, &job.auxiliary, 29000, &job.rotation, None)
        } else {
            bank_words::<25>(
                draws,
                &job.auxiliary,
                30000,
                &job.switching,
                Some(&job.rows),
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{RngCore, SeedableRng, rngs::StdRng};
    type Q = [u64; 4];
    const P: u128 = 0xffff_ffff_0000_0001;
    fn add(x: Q, y: Q) -> Q {
        std::array::from_fn(|i| ((x[i] as u128 + y[i] as u128) % P) as u64)
    }
    fn mul(x: Q, y: Q) -> Q {
        let mut z = [0; 4];
        for (i, a) in x.into_iter().enumerate() {
            for (j, b) in y.into_iter().enumerate() {
                let v = a as u128 * b as u128 % P;
                let k = (i + j) % 4;
                z[k] = ((z[k] as u128 + v * if i + j >= 4 { 7 } else { 1 }) % P) as u64;
            }
        }
        z
    }
    fn decode(bytes: &[u8]) -> Q {
        assert_eq!(bytes[0], 4);
        std::array::from_fn(|i| u64::from_le_bytes(bytes[1 + 8 * i..9 + 8 * i].try_into().unwrap()))
    }

    #[test]
    fn registered_suffix_matches_horner_and_schoolbook() {
        let mut rng = StdRng::seed_from_u64(419);
        let job = VeilJob::sample(&mut rng).unwrap();
        for (left, off, n, tail) in [
            (true, 29000, 186, &job.rotation),
            (false, 30000, 25, &job.switching),
        ] {
            let mut draws: Vec<Vec<u64>> = (0..n + 2)
                .map(|_| (0..4).map(|_| rng.next_u64()).collect())
                .collect();
            draws[0][3] = P as u64 - 1;
            let bank = job.bank(left);
            let bytes = bank.finish(&draws).suffix();
            draws[1].fill(0);
            assert_eq!(bytes, bank.finish(&draws).suffix());
            let block = |i: usize| -> Q {
                job.auxiliary[off + 4 * i..off + 4 * i + 4]
                    .try_into()
                    .unwrap()
            };
            let weight = |i: usize| -> Q { draws[i + 2][..].try_into().unwrap() };
            let gamma = draws[0][..].try_into().unwrap();
            let mut otp = block(n);
            for i in 0..n {
                let pad = block(i)
                    .into_iter()
                    .rev()
                    .fold([0; 4], |acc, c| add(mul(acc, gamma), [c, 0, 0, 0]));
                otp = add(otp, mul(pad, weight(i)));
            }
            assert_eq!(bytes.len(), 7663);
            assert_eq!(decode(&bytes[55..88]), otp);
            assert_eq!(bytes[138], 228);
            for (k, encoded) in bytes[139..].chunks_exact(33).enumerate() {
                let mut expected = tail[4 * k..4 * k + 4].try_into().unwrap();
                if !left {
                    for i in 0..n {
                        expected = add(expected, mul([job.rows[i * 228 + k], 0, 0, 0], weight(i)));
                    }
                }
                assert_eq!(decode(encoded), expected, "coefficient {k}");
            }
        }
    }
}
