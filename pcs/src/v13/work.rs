//! Public resource counters for the prepaid service. A read can move
//! usize::MAX bytes for two credits. Its cumulative traffic needs more
//! than 128 bits even though the initial credit is a u128.

/// Number of units equal to high * 2^64 + low.
pub struct Volume {
    /// Number of complete groups of 2^64 units.
    pub high: u128,
    /// Units in the last group.
    pub low: u64,
}

impl Volume {
    fn zero() -> Self {
        Self { high: 0, low: 0 }
    }

    fn add(&mut self, n: usize) {
        let sum = self.low as u128 + n as u128;
        self.high += sum >> 64;
        self.low = sum as u64;
    }
}

/// Cumulative public work. Each operation counts only after admission.
/// No counter depends on the private point of failure inside verification.
pub struct ServiceWork {
    /// Paid reads, including empty and repeated reads.
    pub reads: u128,
    /// Paid registration attempts, including duplicates.
    pub registrations: u128,
    /// First registrations that returned a packet and a fresh salt.
    pub installations: u128,
    /// All paid submissions, including invalid and negative answers.
    pub submissions: u128,
    /// Submissions through the borrowed byte interface.
    pub encoded: u128,
    /// Message lengths of all raw oracle reads.
    pub raw_input: Volume,
    /// Requested output lengths of all raw oracle reads.
    pub raw_output: Volume,
    /// SHAKE256 rate blocks in the logical read model.
    pub raw_blocks: Volume,
    /// All offered Fields bytes on paid byte submissions.
    pub offered: Volume,
    /// Fields bytes on paid submissions within the decoder size limit.
    /// This includes requests rejected before parsing.
    pub eligible: u128,
}

impl ServiceWork {
    pub(crate) fn new() -> Self {
        Self {
            reads: 0,
            registrations: 0,
            installations: 0,
            submissions: 0,
            encoded: 0,
            raw_input: Volume::zero(),
            raw_output: Volume::zero(),
            raw_blocks: Volume::zero(),
            offered: Volume::zero(),
            eligible: 0,
        }
    }

    pub(crate) fn add_read(&mut self, input: usize, output: usize) {
        self.reads += 1;
        self.raw_input.add(input);
        self.raw_output.add(output);
        let extra = if output == 0 { 0 } else { (output - 1) / 136 };
        self.raw_blocks.add(1 + input / 136 + extra);
    }

    pub(crate) fn add_registration(&mut self, installed: bool) {
        self.registrations += 1;
        if installed {
            self.installations += 1;
        }
    }

    pub(crate) fn add_submission(&mut self, fields: Option<usize>) {
        self.submissions += 1;
        if let Some(n) = fields {
            self.encoded += 1;
            self.offered.add(n);
            if n <= 532009 {
                self.eligible += n as u128;
            }
        }
    }
}

/// Upper bounds in the registered service's logical work model.
///
/// Charge the key once and one online check per paid submission.
/// `work_bound` covers one successful proof per fresh installation.
/// `capped_work_bound` also covers failed local attempts. Both exclude
/// private sampling, arithmetic, allocation and transport overhead.
pub struct WorkBound {
    /// Logical oracle commands. A stream can involve several commands.
    pub commands: u128,
    /// Oracle input, allowing a 42-byte domain per online command.
    pub input_bytes: Volume,
    /// Oracle output bytes.
    pub output_bytes: Volume,
    /// Logical SHAKE256 rate blocks, including padding.
    pub rate_blocks: Volume,
    /// Prover nonce tests, including the winning tests.
    pub nonce_tests: u128,
    /// Prover scalar sampling trials.
    pub scalar_trials: u128,
    /// Encoded Fields bytes in successful local responses.
    pub proof_bytes: u128,
    /// Registration salt bytes consumed, exactly.
    pub salt_bytes: u128,
}

impl Volume {
    // Unlike a read, the fixed charges can exceed a machine word.
    fn increased(&self, n: u128) -> Self {
        let sum = self.low as u128 + n;
        Self {
            high: self.high + (sum >> 64),
            low: sum as u64,
        }
    }
}

impl ServiceWork {
    fn allowance(&self, key: u128, registration: u128, proof: u128, check: u128) -> u128 {
        key + (registration + proof) * self.installations + check * self.submissions
    }

    // Only called on service-owned counters. At most 2^64 slots, fewer
    // than 2^82 submissions and fewer than 2^127 reads fit in one session.
    pub(crate) fn bound(&self) -> WorkBound {
        let online = self.allowance(0, 0, 280_411_292, 7_336);
        let setup = self.allowance(1_052_699, 2_105_390, 0, 0);
        let input = self.allowance(921_957_270, 1_074_661_582, 14_437_707_805, 3_049_837);
        let output = self.allowance(67_372_736, 134_744_960, 17_945_938_888, 443_928);
        let blocks = self.allowance(6_826_040, 8_939_612, 281_578_751, 29_446);
        WorkBound {
            commands: self.reads + setup + online,
            input_bytes: self.raw_input.increased(input + 42 * online),
            output_bytes: self.raw_output.increased(output),
            rate_blocks: self.raw_blocks.increased(blocks),
            nonce_tests: 279_969_792 * self.installations,
            scalar_trials: 5_472 * self.installations,
            proof_bytes: 532_009 * self.installations,
            salt_bytes: 32 * self.installations,
        }
    }
}

/// Logical private sampling allowance. This report is independent of
/// actual rejection counts and of how many local jobs have started.
pub struct PrivateWork {
    /// One potential prover attempt per fresh slot, plus the retry cap.
    pub attempts: u128,
    /// Coefficients requested across all nine buffers, at most.
    pub coefficients: u128,
    /// Upper bound on calls to the private RNG's next_u64.
    pub words: u128,
    /// Candidate bytes returned by the RNG, including rejected words.
    /// Excludes RNG initialization, internal refills and public salts.
    pub candidate_bytes: u128,
}

impl ServiceWork {
    pub(crate) fn private_bound(&self, retry_cap: u64) -> PrivateWork {
        let attempts = self.installations + retry_cap as u128;
        let coefficients = 2_334_052 * attempts;
        let words = 6 * coefficients;
        PrivateWork {
            attempts,
            coefficients,
            words,
            candidate_bytes: 8 * words,
        }
    }
}

/// Upper bounds for the registered PBS and commitment transforms.
///
/// Counts calls and field operations in the row model. Other prover and
/// verification arithmetic, twiddle generation, allocation and copies are
/// separate. A sparse FFT may execute fewer butterflies.
pub struct TransformWork {
    /// Forward 1024-point NTTs for the key, including one order check.
    pub key_forwards: u128,
    /// One PBS per registration and one per local preparation attempt.
    pub evaluations: u128,
    /// Forward 1024-point NTTs on decomposed digits.
    pub digit_forwards: u128,
    /// Inverse 1024-point NTTs on accumulated products.
    pub inverses: u128,
    /// Pointwise multiply-adds in the PBS external products.
    pub multiply_adds: u128,
    /// Base-field elements entering the commitment row encoders.
    pub raw_elements: u128,
    /// Base-field elements after expansion, including zero padding.
    pub encoded_elements: u128,
    /// Subtractions in the conversion to monomial coefficients.
    pub differences: u128,
    /// Radix-2 butterflies reserved for the commitment row FFTs.
    pub butterflies: u128,
}

impl ServiceWork {
    pub(crate) fn transform_bound(&self, retry_cap: u64) -> TransformWork {
        let registrations = self.installations;
        let attempts = self.private_bound(retry_cap).attempts;
        let evaluations = registrations + attempts;
        // Two key trees, four trees per registration. Per preparation
        // allow five base rows, four mask lanes and three quartic rows.
        TransformWork {
            key_forwards: 1 + 23_322,
            evaluations,
            digit_forwards: 11_661 * evaluations,
            inverses: 1_458 * evaluations,
            multiply_adds: 23_881_728 * evaluations,
            raw_elements: 25_192_448 + 23_648_256 * registrations + 332_288 * attempts,
            encoded_elements: 100_769_792 + 94_593_024 * registrations + 1_638_400 * attempts,
            differences: 226_638_848 + 212_640_768 * registrations + 2_447_104 * attempts,
            butterflies: 1_007_325_184 + 945_156_096 * registrations + 13_565_952 * attempts,
        }
    }
}

/// Native 1,024-point negacyclic transforms for key setup and PBS.
/// A lane butterfly uses one sum, one difference and one product.
/// These operations are separate from the commitment FFTs.
pub struct NativeNttWork {
    /// Input words canonicalized by the 64-bit transform adapter.
    pub canonicalizations: u128,
    /// Lane pairs across all ten stages of the forward and inverse NTTs.
    pub butterflies: u128,
    /// Final multiplications by the inverse of 1,024.
    pub scalings: u128,
}

impl TransformWork {
    /// Expand the three native transform counts into field operations.
    /// Always fits for a service report. Caller-built counts may overflow.
    pub fn native_ntt_work(&self) -> Option<NativeNttWork> {
        let Some(forwards) = self.key_forwards.checked_add(self.digit_forwards) else {
            return None;
        };
        let Some(total) = forwards.checked_add(self.inverses) else {
            return None;
        };
        let Some(butterflies) = total.checked_mul(10 * 512) else {
            return None;
        };
        // Both word counts are at most the checked butterfly count.
        Some(NativeNttWork {
            canonicalizations: 1024 * total,
            butterflies,
            scalings: 1024 * self.inverses,
        })
    }
}

/// Funded remote calls in the classical resource model. The total is
/// total_high * 2^128 + total_low. It counts one transition per admitted
/// call, the prepaid verifier allowance and both raw oracle byte streams.
/// Local steps, proof transport and service computation are separate.
pub struct RemoteWork {
    /// Admitted reads, registration attempts and submissions.
    pub requests: u128,
    /// Credits spent, including all prepaid negative decisions.
    pub prepaid: u128,
    /// Least significant 128 bits of the resource total.
    pub total_low: u128,
    /// Remaining bits of the resource total.
    pub total_high: u128,
}

impl ServiceWork {
    // Requests fit in 127 bits. Each raw volume may approach 2^191.
    // Split at 64 bits so even the largest legal sum cannot wrap.
    pub(crate) fn remote(&self) -> RemoteWork {
        let simple = self.reads + self.registrations;
        let requests = simple + self.submissions;
        let prepaid = 2 * simple + 110_580_000_000_001 * self.submissions;
        let low = requests
            + self.raw_input.low as u128
            + self.raw_output.low as u128
            + prepaid as u64 as u128;
        let middle = (low >> 64)
            + (prepaid >> 64)
            + self.raw_input.high as u64 as u128
            + self.raw_output.high as u64 as u128;
        let high = (middle >> 64) + (self.raw_input.high >> 64) + (self.raw_output.high >> 64);
        RemoteWork {
            requests,
            prepaid,
            total_low: ((middle as u64 as u128) << 64) + low as u64 as u128,
            total_high: high,
        }
    }
}

/// Logical oracle traffic for local attempts under a shared retry cap.
///
/// Includes all nonce searches and covers failures at any stage. The
/// allowance uses public counters, independent of how many jobs ran.
/// Includes neither key setup nor paid remote operations.
pub struct OracleWork {
    /// One first attempt per installed slot plus the shared retry cap.
    pub attempts: u128,
    /// Logical oracle commands including stream operations.
    pub commands: u128,
    /// Absorbed bytes, including framing and domain separation.
    pub input_bytes: u128,
    /// Requested bytes, including rejected draws.
    pub output_bytes: u128,
    /// SHAKE256 rate blocks including padding.
    pub rate_blocks: u128,
    /// All candidate nonce tests, including winners.
    pub nonce_tests: u128,
    /// Scalar trials, including rejected candidates.
    pub scalar_trials: u128,
}

impl ServiceWork {
    pub(crate) fn oracle_bound(&self, retry_cap: u64) -> OracleWork {
        let attempts = self.installations + retry_cap as u128;
        OracleWork {
            attempts,
            commands: 280_411_292 * attempts,
            input_bytes: 26_426_908_934 * attempts,
            output_bytes: 17_945_938_888 * attempts,
            rate_blocks: 283_138_884 * attempts,
            nonce_tests: 279_969_792 * attempts,
            scalar_trials: 5_472 * attempts,
        }
    }

    // Combine the local allowance with setup and remote work. The local
    // allowance already includes the 42-byte domain where applicable.
    pub(crate) fn capped_bound(&self, retry_cap: u64) -> WorkBound {
        let local = self.oracle_bound(retry_cap);
        let commands = self.allowance(1_052_699, 2_105_390, 0, 7_336);
        let input = self.allowance(921_957_270, 1_074_661_582, 0, 3_049_837 + 42 * 7_336);
        let output = self.allowance(67_372_736, 134_744_960, 0, 443_928);
        let blocks = self.allowance(6_826_040, 8_939_612, 0, 29_446);
        WorkBound {
            commands: self.reads + commands + local.commands,
            input_bytes: self.raw_input.increased(input + local.input_bytes),
            output_bytes: self.raw_output.increased(output + local.output_bytes),
            rate_blocks: self.raw_blocks.increased(blocks + local.rate_blocks),
            nonce_tests: local.nonce_tests,
            scalar_trials: local.scalar_trials,
            proof_bytes: 532_009 * self.installations,
            salt_bytes: 32 * self.installations,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capped_oracle_limits_fit_full_counter_ranges() {
        let mut w = ServiceWork::new();
        w.installations = 1 << 64;
        w.submissions = (1 << 82) - 1;
        w.reads = u128::MAX / 2;
        w.raw_input.high = u128::MAX / 2;
        w.raw_input.low = u64::MAX;
        let a = w.oracle_bound(u64::MAX);
        assert_eq!(a.attempts, (1 << 65) - 1);
        assert_eq!(a.scalar_trials, 608 * 9 * a.attempts);
        assert_eq!(a.nonce_tests, w.mining_bound(u64::MAX).nonce_tests);
        let b = w.capped_bound(u64::MAX);
        let input = a.input_bytes
            + 921_957_270
            + 1_074_661_582 * w.installations
            + 3_357_949 * w.submissions;
        assert_eq!(b.input_bytes.high, (1 << 127) + ((input - 1) >> 64));
        assert_eq!(b.input_bytes.low, (input - 1) as u64);
        assert_eq!(
            b.commands,
            w.reads + 1_052_699 + 2_105_390 * w.installations + 7_336 * w.submissions + a.commands
        );
        assert_eq!(b.salt_bytes, 32 * w.installations);
        assert_eq!(b.proof_bytes, 532_009 * w.installations);
    }

    #[test]
    fn local_oracles_replace_the_success_only_allowance() {
        let mut w = ServiceWork::new();
        w.add_read(136, 137);
        w.add_registration(true);
        w.add_registration(false);
        w.add_submission(None);
        let local = w.oracle_bound(2);
        let session = w.capped_bound(2);
        assert_eq!(local.attempts, 3);
        assert_eq!(local.commands, 3 * 280_411_292);
        assert_eq!(local.input_bytes, 3 * (26_117_908_934 + 618 * 500_000));
        assert_eq!(
            local.rate_blocks,
            3 * ((38_197_888_253 + 618 * 500_000) / 136)
        );
        assert_eq!(
            session.output_bytes.low as u128,
            137 + 67_372_736 + 134_744_960 + 443_928 + local.output_bytes
        );
        assert_eq!(
            session.rate_blocks.low as u128,
            3 + 6_826_040 + 8_939_612 + 29_446 + local.rate_blocks
        );
        assert_eq!(session.nonce_tests, w.mining_bound(2).nonce_tests);
        assert_eq!(session.scalar_trials, local.scalar_trials);
        assert_eq!(session.proof_bytes, w.bound().proof_bytes);
    }

    #[test]
    fn resource_total_above_192_bits() {
        let mut w = ServiceWork::new();
        // Each of 2^127 - 1 reads transfers 2^64 - 1 bytes in each direction.
        let n = u128::MAX / 2;
        let bytes = || Volume {
            high: n - (1u128 << 63),
            low: 1,
        };
        w.reads = n;
        w.raw_input = bytes();
        w.raw_output = bytes();
        let r = w.remote();
        assert_eq!((r.requests, r.prepaid), (n, 2 * n));
        assert_eq!(r.total_high, 1u128 << 64);
        assert_eq!(r.total_low, n - (1u128 << 65));
    }

    #[test]
    fn resource_total_counts_all_admitted_attempts() {
        let mut w = ServiceWork::new();
        w.add_read(39, 71);
        w.add_registration(true);
        w.add_registration(false);
        w.add_submission(None);
        w.add_submission(Some(532_010));
        let r = w.remote();
        assert_eq!(r.requests, 5);
        assert_eq!(r.prepaid, 6 + 2 * 110_580_000_000_001);
        assert_eq!((r.total_high, r.total_low), (0, r.prepaid + 5 + 39 + 71));
        assert_eq!(w.offered.low, 532_010);
    }

    #[test]
    fn transforms_follow_tree_geometry_and_folds() {
        use super::super::{Tree, geometry};
        let mut w = ServiceWork::new();
        let setup = w.transform_bound(0);
        assert_eq!(setup.key_forwards, 1 + 2 * (728 * 16 + 13));
        assert_eq!(setup.evaluations, 0);
        w.add_registration(true);
        w.add_registration(false);
        w.add_submission(None);
        let b = w.transform_bound(2);
        assert_eq!(b.evaluations, 4);
        assert_eq!(b.digit_forwards, 4 * (728 * 16 + 13));
        assert_eq!(b.inverses, 4 * (728 + 1) * 2);
        assert_eq!(b.multiply_adds, b.digit_forwards * 2 * 1024);

        let mut raw = 0;
        let mut encoded = 0;
        let mut differences = 0;
        let mut butterflies = 0;
        let mut rows = |count: u128, input: u128, output: u128| {
            raw += count * input;
            encoded += count * output;
            differences += count * (input / 2) * input.ilog2() as u128;
            butterflies += count * (output / 2) * output.ilog2() as u128;
        };
        for tree in [
            Tree::Blind,
            Tree::Switch,
            Tree::Witness,
            Tree::Flags,
            Tree::Coefficients,
            Tree::Borrows,
        ] {
            let (depth, count, width, _) = geometry(&tree);
            let size = (width as u128) << depth;
            rows(count as u128, size / 4, size);
        }
        for _ in 0..3 {
            rows(5 + 4, 32768, 4 << 15);
            rows(4, 32768 >> 2, 8 << 13);
            rows(4, 32768 >> 5, 8 << 12);
            rows(4, 32768 >> 8, 2 << 13);
        }
        assert_eq!(b.raw_elements, raw);
        assert_eq!(b.encoded_elements, encoded);
        assert_eq!(b.differences, differences);
        assert_eq!(b.butterflies, butterflies);
        w.installations = 1 << 64;
        let max = w.transform_bound(u64::MAX);
        assert_eq!(max.evaluations, (3 << 64) - 1);
        assert!(max.butterflies < 1 << 96);
    }

    #[test]
    fn native_transform_costs_and_overflow() {
        let mut w = ServiceWork::new();
        for (slots, cap) in [(0, 0), (1, 2), (1 << 64, u64::MAX)] {
            w.installations = slots;
            let total = w.transform_bound(cap);
            let ntt = total.native_ntt_work().unwrap();
            let key = 1 + 2 * (728 * 16 + 13);
            let jobs = 2 * slots + u128::from(cap);
            let backward = 2 * (728 + 1) * jobs;
            let transforms = key + (728 * 16 + 13) * jobs + backward;
            assert_eq!(ntt.canonicalizations, transforms * 1024);
            assert_eq!(ntt.butterflies, transforms * 512 * 10);
            assert_eq!(ntt.scalings, backward * 1024);
        }
        let mut max = ServiceWork::new().transform_bound(0);
        max.key_forwards = u128::MAX;
        max.digit_forwards = 1;
        assert!(max.native_ntt_work().is_none());
        max.digit_forwards = 0;
        max.inverses = 1;
        assert!(max.native_ntt_work().is_none());
        max.key_forwards = 0;
        max.inverses = u128::MAX / 5120;
        assert_eq!(max.native_ntt_work().unwrap().scalings, max.inverses * 1024);
        max.inverses += 1;
        assert!(max.native_ntt_work().is_none());
    }

    #[test]
    fn private_work_includes_optional_retries() {
        let mut w = ServiceWork::new();
        assert_eq!(w.private_bound(0).words, 0);
        w.add_registration(true);
        w.add_registration(false);
        w.add_submission(None);
        let bound = w.private_bound(2);
        assert_eq!(bound.attempts, 3);
        assert_eq!(bound.coefficients, 3 * 2_334_052);
        assert_eq!(bound.words, 3 * 14_004_312);
        assert_eq!(bound.candidate_bytes, 3 * 112_034_496);
        w.installations = 1 << 64;
        let max = w.private_bound(u64::MAX);
        assert_eq!(max.attempts, (1 << 65) - 1);
        assert_eq!(max.candidate_bytes, ((1 << 65) - 1) * 112_034_496);
    }

    #[test]
    fn volume_carries_into_the_next_word() {
        let mut v = Volume {
            high: 17,
            low: u64::MAX - 2,
        };
        v.add(2);
        assert_eq!((v.high, v.low), (17, u64::MAX));
        v.add(1);
        assert_eq!((v.high, v.low), (18, 0));
        v.add(usize::MAX);
        assert_eq!((v.high, v.low), (18, usize::MAX as u64));
    }

    #[test]
    fn bound_includes_one_setup_even_with_zero_credit() {
        let w = ServiceWork::new();
        let b = w.bound();
        assert_eq!(b.commands, 1_052_699);
        assert_eq!(b.input_bytes.low, 921_957_270);
        assert_eq!(b.output_bytes.low, 67_372_736);
        assert_eq!(b.rate_blocks.low, 6_826_040);
        assert_eq!((b.nonce_tests, b.scalar_trials), (0, 0));
        assert_eq!((b.proof_bytes, b.salt_bytes), (0, 0));
    }

    #[test]
    fn bound_keeps_wide_totals_and_carries() {
        let mut w = ServiceWork::new();
        w.reads = u128::MAX / 2;
        w.raw_input = Volume {
            high: w.reads - 1,
            low: u64::MAX,
        };
        let b = w.bound();
        assert_eq!(b.commands, w.reads + 1_052_699);
        assert_eq!(b.input_bytes.high, w.reads);
        assert_eq!(b.input_bytes.low, 921_957_269);

        let mut w = ServiceWork::new();
        w.registrations = u64::MAX as u128;
        w.installations = w.registrations;
        w.submissions = (u128::MAX - 2 * w.registrations) / 110_580_000_000_001;
        let b = w.bound();
        let online = 280_411_292 * w.installations + 7_336 * w.submissions;
        let bytes = 921_957_270
            + 15_512_369_387 * w.installations
            + 3_049_837 * w.submissions
            + 42 * online;
        assert_eq!(b.input_bytes.low, bytes as u64);
        assert_eq!(b.input_bytes.high, bytes >> 64);
        assert_eq!(b.salt_bytes, w.installations * 32);
        assert!(b.rate_blocks.high > 0);
        assert!(b.output_bytes.high > 0);
    }

    #[test]
    fn fields_meter_separates_admission_and_size() {
        let mut w = ServiceWork::new();
        for n in [None, Some(usize::MAX), Some(532009), Some(532010), Some(0)] {
            w.add_submission(n);
        }
        assert_eq!((w.encoded, w.submissions, w.eligible), (4, 5, 532009));
        assert_eq!(
            (w.offered.high << 64) + w.offered.low as u128,
            usize::MAX as u128 + 1064019
        );
    }
}
