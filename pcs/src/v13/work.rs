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
/// Charge the key once, one local proof per fresh installation and a full
/// online check per paid submission. Only the public counters affect these
/// bounds. They exclude failed local prover attempts, random pad generation,
/// arithmetic, allocation and transport overhead.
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

#[cfg(test)]
mod tests {
    use super::*;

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
