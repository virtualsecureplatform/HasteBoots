//! One snapshot of the public bounds for the retry-limited service.
use super::mining::MiningWork;
use super::retry::{RetryLimit, allowance};
use super::work::{
    NativeNttWork, OracleWork, PrivateWork, RemoteWork, ServiceWork, TransformWork, WorkBound,
};

/// Public bounds through the current service counters, with the initial
/// retry allowance. The narrower reports overlap and must not be summed.
pub struct CappedResources {
    /// Configured width of each table and of the retry flags.
    pub slots: usize,
    /// Paid client operations, prepaid credits and raw transfer.
    pub remote: RemoteWork,
    /// Local sampling, including unsuccessful attempts.
    pub private: PrivateWork,
    /// PBS and row encoders, including key setup.
    pub transforms: TransformWork,
    /// Native table operations for the NTTs in `transforms`.
    pub native: NativeNttWork,
    /// Nonce searches included in `oracles`.
    pub mining: MiningWork,
    /// Local oracle work included in `total`.
    pub oracles: OracleWork,
    /// Session-wide logical oracle work, local proof payloads and salts.
    pub total: WorkBound,
}

pub(crate) fn collect(
    slots: usize,
    policy: &Option<RetryLimit>,
    counters: &ServiceWork,
) -> Option<CappedResources> {
    let Some(cap) = allowance(policy) else {
        return None;
    };
    let transforms = counters.transform_bound(cap);
    let Some(native) = transforms.native_ntt_work() else {
        return None;
    };
    Some(CappedResources {
        slots,
        remote: counters.remote(),
        private: counters.private_bound(cap),
        transforms,
        native,
        mining: counters.mining_bound(cap),
        oracles: counters.oracle_bound(cap),
        total: counters.capped_bound(cap),
    })
}

/// Optional prices for the operations in a capped service report.
/// All weights default to zero. Select the dimensions to charge and
/// account for any overlap, such as logical bytes and rate blocks.
/// No time, energy or machine-specific price is assumed.
#[derive(Default)]
pub struct ResourceWeights {
    /// One configured registry entry, verifier entry and retry flag.
    pub slot: u32,
    /// One reserved local preparation.
    pub attempt: u32,
    /// One candidate u64 from the private word source.
    pub private_word: u32,
    /// One PBS evaluation, for overhead outside the priced operations.
    pub evaluation: u32,
    /// One pointwise PBS multiply-add.
    pub multiply_add: u32,
    /// One native NTT input coefficient.
    pub canonicalization: u32,
    /// One native NTT butterfly.
    pub ntt_butterfly: u32,
    /// One native inverse NTT scaling.
    pub scaling: u32,
    /// One input element of a commitment row.
    pub raw_element: u32,
    /// One output element of a commitment row.
    pub encoded_element: u32,
    /// One subtraction in row conversion.
    pub difference: u32,
    /// One commitment FFT butterfly.
    pub fft_butterfly: u32,
    /// One logical oracle command.
    pub command: u32,
    /// One byte of oracle input.
    pub input_byte: u32,
    /// One byte of oracle output.
    pub output_byte: u32,
    /// One logical SHAKE256 rate block.
    pub rate_block: u32,
    /// One prover nonce candidate.
    pub nonce_test: u32,
    /// One prover scalar sampling trial.
    pub scalar_trial: u32,
    /// One proof payload byte.
    pub proof_byte: u32,
    /// One registration salt byte.
    pub salt_byte: u32,
}

/// Exact nonnegative weighted sum, equal to high * 2^128 + low.
pub struct WeightedCost {
    /// Least significant 128 bits.
    pub low: u128,
    /// Remaining bits.
    pub high: u128,
}

impl WeightedCost {
    // Each contribution has fewer than 2^192 units at price below 2^32.
    // Twenty such terms fit below 2^229. Split the product at 64-bit
    // boundaries so all intermediate operations fit in u128.
    fn add_volume(&mut self, value: &super::work::Volume, price: u32) {
        let p = price as u128;
        let bottom = value.low as u128 * p + self.low as u64 as u128;
        let center = value.high as u64 as u128 * p + (self.low >> 64) + (bottom >> 64);
        self.high += (value.high >> 64) * p + (center >> 64);
        self.low = ((center as u64 as u128) << 64) + bottom as u64 as u128;
    }

    pub(crate) fn add(&mut self, value: u128, price: u32) {
        self.add_volume(
            &super::work::Volume {
                high: value >> 64,
                low: value as u64,
            },
            price,
        );
    }
}

// Internal controller charge for measurements. Each contact's raw or
// proof payload is already present in the transfer totals.
pub(crate) fn controller_cost(
    decoded: u128,
    prepaid: u128,
    advice: &[u8],
    additional: u128,
) -> WeightedCost {
    let mut sum = WeightedCost { low: 0, high: 0 };
    sum.add(decoded, 1);
    sum.add(prepaid, 1);
    sum.add(advice.len() as u128, 1);
    sum.add(additional, 1);
    sum
}

// The program's contact count already includes each admitted request.
// Only the prepaid term and transfer volumes need to be added here.
pub(crate) fn program_cost(
    counters: &ServiceWork,
    used: &super::clock::Ticks,
    advice: &[u8],
    additional: u128,
) -> WeightedCost {
    let mut sum = WeightedCost { low: 0, high: 0 };
    let remote = counters.remote();
    sum.add(advice.len() as u128, 1);
    sum.add(additional, 1);
    sum.add(used.steps, 1);
    sum.add(used.keys, 1);
    sum.add(used.calls, 1);
    sum.add(remote.prepaid, 1);
    sum.add_volume(&counters.raw_input, 1);
    sum.add_volume(&counters.raw_output, 1);
    sum.add_volume(&counters.offered, 1);
    sum
}

impl CappedResources {
    /// Price the service bounds using the provided nonnegative weights.
    /// The combined oracle totals already include local work and mining.
    /// Remote admission credits, client computation and transport remain
    /// separate. The result is exact even for maximum weights and volumes.
    pub fn weighted_cost(&self, prices: &ResourceWeights) -> WeightedCost {
        let mut sum = WeightedCost { low: 0, high: 0 };
        sum.add(self.slots as u128, prices.slot);
        sum.add(self.private.attempts, prices.attempt);
        sum.add(self.private.words, prices.private_word);
        sum.add(self.transforms.evaluations, prices.evaluation);
        sum.add(self.transforms.multiply_adds, prices.multiply_add);
        sum.add(self.native.canonicalizations, prices.canonicalization);
        sum.add(self.native.butterflies, prices.ntt_butterfly);
        sum.add(self.native.scalings, prices.scaling);
        sum.add(self.transforms.raw_elements, prices.raw_element);
        sum.add(self.transforms.encoded_elements, prices.encoded_element);
        sum.add(self.transforms.differences, prices.difference);
        sum.add(self.transforms.butterflies, prices.fft_butterfly);
        sum.add(self.total.commands, prices.command);
        sum.add_volume(&self.total.input_bytes, prices.input_byte);
        sum.add_volume(&self.total.output_bytes, prices.output_byte);
        sum.add_volume(&self.total.rate_blocks, prices.rate_block);
        sum.add(self.total.nonce_tests, prices.nonce_test);
        sum.add(self.total.scalar_trials, prices.scalar_trial);
        sum.add(self.total.proof_bytes, prices.proof_byte);
        sum.add(self.total.salt_bytes, prices.salt_byte);
        sum
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v13::Volume;

    #[test]
    fn wide_classical_charge_and_checked_resumption() {
        use super::super::{clock::Ticks, work::Volume};
        let largest = || Volume {
            high: u128::MAX,
            low: u64::MAX,
        };
        let mut work = ServiceWork::new();
        work.raw_input = largest();
        work.raw_output = largest();
        work.offered = largest();
        let steps = |s, k, c| Ticks {
            steps: s,
            keys: k,
            calls: c,
        };
        let all = steps(u128::MAX, u128::MAX, u128::MAX);
        let price = program_cost(&work, &all, b"1234567", u128::MAX);
        assert_eq!((price.high, price.low), ((3 << 64) + 4, 0));
        assert!(all.checked_sum(&steps(1, 0, 0)).is_none());
        assert!(all.checked_sum(&steps(0, 1, 0)).is_none());
        assert!(all.checked_sum(&steps(0, 0, 1)).is_none());
        assert_eq!(all.checked_sum(&steps(0, 0, 0)), Some(all));
        work = ServiceWork::new();
        work.reads = 2;
        work.registrations = 1;
        work.submissions = 1;
        let cost = program_cost(&work, &steps(2, 3, 5), b"xyz", 7);
        assert_eq!(
            (cost.high, cost.low),
            (0, 110_580_000_000_001 + 6 + 10 + 3 + 7)
        );
    }

    fn snapshot() -> CappedResources {
        let mut counters = ServiceWork::new();
        counters.installations = 1;
        let policy = Some(RetryLimit::new(1, 2));
        collect(1, &policy, &counters).unwrap()
    }

    #[test]
    fn selected_costs_do_not_add_the_component_reports_twice() {
        let q = snapshot();
        let mut prices = ResourceWeights::default();
        let zero = q.weighted_cost(&prices);
        assert_eq!((zero.high, zero.low), (0, 0));
        prices.slot = 1;
        prices.private_word = 3;
        prices.command = 5;
        prices.ntt_butterfly = 7;
        prices.nonce_test = 11;
        let cost = q.weighted_cost(&prices);
        let expected = 1
            + 3 * q.private.words
            + 5 * q.total.commands
            + 7 * q.native.butterflies
            + 11 * q.total.nonce_tests;
        assert_eq!((cost.high, cost.low), (0, expected));
    }

    #[test]
    fn carries_across_both_words() {
        let mut cost = WeightedCost { high: 0, low: 0 };
        cost.add(u128::MAX, 1);
        cost.add(1, 1);
        assert_eq!((cost.high, cost.low), (1, 0));
        cost.add_volume(
            &Volume {
                high: u128::MAX,
                low: u64::MAX,
            },
            u32::MAX,
        );
        assert_eq!(cost.high, (u32::MAX as u128) << 64);
        assert_eq!(cost.low, u128::MAX - u32::MAX as u128 + 1);
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn every_counter_and_price_at_maximum() {
        let mut q = snapshot();
        q.slots = usize::MAX;
        q.private.attempts = u128::MAX;
        q.private.words = u128::MAX;
        q.transforms.evaluations = u128::MAX;
        q.transforms.multiply_adds = u128::MAX;
        q.native.canonicalizations = u128::MAX;
        q.native.butterflies = u128::MAX;
        q.native.scalings = u128::MAX;
        q.transforms.raw_elements = u128::MAX;
        q.transforms.encoded_elements = u128::MAX;
        q.transforms.differences = u128::MAX;
        q.transforms.butterflies = u128::MAX;
        q.total.commands = u128::MAX;
        q.total.input_bytes = Volume {
            high: u128::MAX,
            low: u64::MAX,
        };
        q.total.output_bytes = Volume {
            high: u128::MAX,
            low: u64::MAX,
        };
        q.total.rate_blocks = Volume {
            high: u128::MAX,
            low: u64::MAX,
        };
        q.total.nonce_tests = u128::MAX;
        q.total.scalar_trials = u128::MAX;
        q.total.proof_bytes = u128::MAX;
        q.total.salt_bytes = u128::MAX;
        let prices = ResourceWeights {
            slot: u32::MAX,
            attempt: u32::MAX,
            private_word: u32::MAX,
            evaluation: u32::MAX,
            multiply_add: u32::MAX,
            canonicalization: u32::MAX,
            ntt_butterfly: u32::MAX,
            scaling: u32::MAX,
            raw_element: u32::MAX,
            encoded_element: u32::MAX,
            difference: u32::MAX,
            fft_butterfly: u32::MAX,
            command: u32::MAX,
            input_byte: u32::MAX,
            output_byte: u32::MAX,
            rate_block: u32::MAX,
            nonce_test: u32::MAX,
            scalar_trial: u32::MAX,
            proof_byte: u32::MAX,
            salt_byte: u32::MAX,
        };
        let cost = q.weighted_cost(&prices);
        // (2^32 - 1) * ((2^64 - 1) + 16*(2^128 - 1) + 3*(2^192 - 1))
        assert_eq!(cost.high, 0x0000_0002_ffff_fffd_0000_000f_ffff_fff0);
        assert_eq!(cost.low, 0x0000_0000_ffff_fffe_ffff_ffec_0000_0014);
    }
}
