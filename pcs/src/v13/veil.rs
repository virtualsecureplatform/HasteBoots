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

    pub(in crate::v13) fn bank(&self, rotation: bool) -> Bank<'_> {
        Bank {
            job: self,
            rotation,
        }
    }
}

/// Private data shared by registered row folds and their masked openings.
/// Sample once per proof. Discard the entire job if any draw exhausts its budget.
pub struct MaskedJob {
    /// The same auxiliary memory and tails used to generate the stage suffixes.
    pub veil: VeilJob,
    rotation_mask: Box<fold::MaskWords>,
    switching_mask: Box<fold::MaskWords>,
}

impl MaskedJob {
    /// Fill the VEIL buffers first, then streams three and five in order.
    pub fn sample<R: rand::CryptoRng>(rng: &mut R) -> Option<Self> {
        Some(Self {
            veil: VeilJob::sample(rng)?,
            rotation_mask: super::rows::sample_private(rng)?,
            switching_mask: super::rows::sample_private(rng)?,
        })
    }

    /// Return the four canonical coordinates for an index below 2^18.
    pub fn rotation_mask(&self, index: usize) -> Option<fold::Cell> {
        fold::mask_coefficient(&self.rotation_mask, index)
    }

    /// Return the four canonical coordinates for an index below 2^18.
    pub fn switching_mask(&self, index: usize) -> Option<fold::Cell> {
        fold::mask_coefficient(&self.switching_mask, index)
    }
}

/// All nine private field streams for one registered proof.
/// The first two arrays supply the tails after the lookup histograms.
/// The last mask has 2^15 quartic coefficients.
pub struct ProofCoins {
    /// Stream one, indexed by the absolute rotation multiplicity position.
    pub first: Box<Auxiliary>,
    /// Stream two, indexed by the absolute switching multiplicity position.
    pub second: Box<Auxiliary>,
    final_mask: Box<[u64; 131072]>,
    /// Stage masks, auxiliary memory and VEIL buffers for this same proof.
    pub stages: MaskedJob,
}

impl ProofCoins {
    /// Attempt each buffer once, propagating any exhaustion to the caller.
    pub fn sample<R: rand::CryptoRng>(rng: &mut R) -> Option<Self> {
        Some(Self {
            first: super::rows::sample_private(rng)?,
            second: super::rows::sample_private(rng)?,
            final_mask: super::rows::sample_private(rng)?,
            stages: MaskedJob::sample(rng)?,
        })
    }

    pub(in crate::v13) fn final_words(&self) -> &[u64; 131072] {
        &self.final_mask
    }

    /// Return the final mask in the same coordinate order as the stage masks.
    pub fn final_mask(&self, index: usize) -> Option<fold::Cell> {
        fold::mask_coefficient(&self.final_mask, index)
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

#[inline]
pub(super) fn gate_product(a: fold::Cell, b: fold::Cell, pad: fold::Cell) -> fold::Cell {
    canonical(quartic(&a) * quartic(&b) + quartic(&pad))
}

#[inline]
pub(super) fn horner(
    gamma: fold::Cell,
    c0: fold::Cell,
    c1: fold::Cell,
    c2: fold::Cell,
    c3: fold::Cell,
    pad: fold::Cell,
) -> fold::Cell {
    let gamma = quartic(&gamma);
    let c0 = quartic(&c0);
    let c1 = quartic(&c1);
    let c2 = quartic(&c2);
    let c3 = quartic(&c3);
    let pad = quartic(&pad);
    let poly = ((c3 * gamma + c2) * gamma + c1) * gamma + c0;
    let otp = pad + poly;
    canonical(otp)
}

impl VeilSource for Bank<'_> {
    /// Called by scalar replay after gamma, beta and all row challenges.
    ///
    /// # Panics
    /// Direct callers must supply the complete history with four words per draw.
    /// Missing rows or short field elements may panic.
    fn finish(&self, draws: &[Vec<u64>]) -> VeilWords {
        let job = self.job;
        let (otp, tail) = if self.rotation {
            fold::bank_output::<186>(draws, &job.auxiliary, 29000, &job.rotation, None)
        } else {
            fold::bank_output::<25>(
                draws,
                &job.auxiliary,
                30000,
                &job.switching,
                Some(&job.rows),
            )
        };
        VeilWords::new(otp, tail).expect("228 quartic coefficients")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{RngCore, SeedableRng, rngs::StdRng};
    struct Counter {
        next: u64,
        stop: u64,
    }
    impl rand::CryptoRng for Counter {}
    impl RngCore for Counter {
        fn next_u64(&mut self) -> u64 {
            let i = self.next;
            self.next += 1;
            if i >= self.stop { u64::MAX } else { i }
        }
        fn next_u32(&mut self) -> u32 {
            unreachable!()
        }
        fn fill_bytes(&mut self, _: &mut [u8]) {
            unreachable!()
        }
    }

    #[test]
    fn mask_streams_share_the_job_and_keep_coordinate_order() {
        let mut rng = Counter {
            next: 0,
            stop: u64::MAX,
        };
        let job = MaskedJob::sample(&mut rng).unwrap();
        assert_eq!(rng.next, 40292 + 2 * 1048576);
        assert_eq!(job.veil.rows[5699], 40291);
        for i in 0..262144 {
            let p = 40292 + 4 * i as u64;
            assert_eq!(
                job.rotation_mask(i),
                Some(std::array::from_fn(|j| p + j as u64))
            );
            assert_eq!(
                job.switching_mask(i),
                Some(std::array::from_fn(|j| p + 1048576 + j as u64))
            );
        }
        for i in [262144, usize::MAX] {
            assert_eq!(job.rotation_mask(i), None);
            assert_eq!(job.switching_mask(i), None);
        }
    }

    #[test]
    fn mask_exhaustion_aborts_the_job() {
        for stop in [40292, 40292 + 1048576, 40292 + 2 * 1048576 - 1] {
            let mut rng = Counter { next: 0, stop };
            assert!(MaskedJob::sample(&mut rng).is_none());
            assert_eq!(rng.next, stop + 6);
        }
    }

    #[test]
    fn nine_stream_order_and_failure_propagation() {
        let mut rng = Counter {
            next: 0,
            stop: u64::MAX,
        };
        let job = ProofCoins::sample(&mut rng).unwrap();
        assert_eq!(rng.next, 2334052);
        for i in 0..32768 {
            assert_eq!(job.first[i], i as u64);
            assert_eq!(job.second[i], 32768 + i as u64);
            assert_eq!(
                job.final_mask(i),
                Some(std::array::from_fn(|j| 65536 + (4 * i + j) as u64))
            );
        }
        assert_eq!(job.final_mask(32768), None);
        assert_eq!(job.final_mask(usize::MAX), None);
        assert_eq!(job.stages.veil.auxiliary[0], 196608);
        assert_eq!(
            job.stages.switching_mask(262143),
            Some([2334048, 2334049, 2334050, 2334051])
        );
        for stop in [
            0, 32768, 65536, 196608, 229376, 230288, 231200, 236900, 1285476,
        ] {
            let mut broken = Counter { next: 0, stop };
            assert!(ProofCoins::sample(&mut broken).is_none());
            assert_eq!(broken.next, stop + 6);
        }
    }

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
