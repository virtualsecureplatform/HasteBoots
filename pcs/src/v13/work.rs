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

#[cfg(test)]
mod tests {
    use super::*;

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
