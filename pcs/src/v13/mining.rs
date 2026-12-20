//! Online nonce search for one registered proof, shared across all rounds.
use super::{ChallengeOracle, ForkOracle, whir_mine, whir_seed};

const ROUNDS: u8 = 4;
const TESTS: u64 = 267 * (1 << 18);
// Upper bound on the complete registered transcript after the final draw.
const POST: usize = 68_672;

/// A failed search spends its round too. Keep the budget with the
/// transcript so moving into another round never resets it.
pub(crate) struct Searches {
    remaining: u8,
}

impl Searches {
    pub(crate) fn new() -> Self {
        Self { remaining: ROUNDS }
    }

    pub(crate) fn run<D: ChallengeOracle + ForkOracle>(
        &mut self,
        domain: &D,
        post: Vec<u8>,
    ) -> Option<(Vec<u8>, [u8; 32], u64)> {
        if self.remaining == 0 || post.len() > POST {
            return None;
        }
        self.remaining -= 1;
        let (next, seed) = whir_seed(domain, post);
        let Some(nonce) = whir_mine(domain, &seed, TESTS) else {
            return None;
        };
        Some((next, seed, nonce))
    }
}

/// Reservation for local nonce searches including failed preparations.
/// This overlaps the successful proofs in `work_bound()`. It counts the
/// seed challenges and tests only, excluding coset draws and shifts.
pub struct MiningWork {
    /// At most four seed challenges per preparation attempt.
    pub searches: u128,
    /// Includes the winning test and fully exhausted searches.
    pub nonce_tests: u128,
    /// Two logical commands per seed plus one per test.
    pub commands: u128,
    /// Absorbed bytes with one 42-byte domain per SHAKE256 input.
    pub input_bytes: u128,
    /// 32 bytes per seed and 64 per nonce test.
    pub output_bytes: u128,
    /// SHAKE256 rate blocks including padding.
    pub rate_blocks: u128,
}

impl super::work::ServiceWork {
    pub(crate) fn mining_bound(&self, retry_cap: u64) -> MiningWork {
        let searches = ROUNDS as u128 * (self.installations + retry_cap as u128);
        let tests = TESTS as u128 * searches;
        // One seed request frame takes 41 bytes, a nonce frame 51.
        let seed_bytes = POST as u128 + 41 + 42;
        MiningWork {
            searches,
            nonce_tests: tests,
            commands: 2 * searches + tests,
            input_bytes: seed_bytes * searches + 93 * tests,
            output_bytes: 32 * searches + 64 * tests,
            rate_blocks: (1 + seed_bytes / 136) * searches + tests,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    struct Schedule {
        seeds: Cell<u64>,
        tests: Cell<u64>,
        accept: u64,
    }

    impl ChallengeOracle for Schedule {
        fn bytes<const N: usize>(&self, input: &[u8]) -> [u8; N] {
            assert_eq!(N, 32);
            assert!(input.len() <= POST + 41);
            self.seeds.set(self.seeds.get() + 1);
            [0x5a; N]
        }
    }

    impl ForkOracle for Schedule {
        fn read64(&self, input: &[u8]) -> [u8; 64] {
            let candidate = u64::from_le_bytes(input[43..].try_into().unwrap());
            self.tests.set(self.tests.get() + 1);
            [u8::from(candidate != self.accept); 64]
        }

        fn start(&self, _: &[u8]) {
            unreachable!()
        }
    }

    #[test]
    fn one_cursor_per_attempt() {
        let mut rounds = Searches::new();
        let domain = Schedule {
            seeds: Cell::new(0),
            tests: Cell::new(0),
            accept: 3,
        };
        assert!(rounds.run(&domain, vec![0; POST + 1]).is_none());
        assert_eq!((domain.seeds.get(), domain.tests.get()), (0, 0));
        for i in 1..=4 {
            let (post, seed, nonce) = rounds.run(&domain, vec![0; POST]).unwrap();
            assert_eq!(post.len(), POST + 106);
            assert_eq!(seed, [0x5a; 32]);
            assert_eq!(nonce, 3);
            assert_eq!((domain.seeds.get(), domain.tests.get()), (i, 4 * i));
        }
        assert!(rounds.run(&domain, Vec::new()).is_none());
        assert_eq!((domain.seeds.get(), domain.tests.get()), (4, 16));
    }

    #[test]
    #[ignore = "exercise the entire registered nonce range"]
    fn search_exhaustion_spends_the_last_round() {
        let mut rounds = Searches { remaining: 1 };
        let domain = Schedule {
            seeds: Cell::new(0),
            tests: Cell::new(0),
            accept: TESTS,
        };
        assert!(rounds.run(&domain, Vec::new()).is_none());
        assert!(rounds.run(&domain, Vec::new()).is_none());
        assert_eq!((domain.seeds.get(), domain.tests.get()), (1, 69_992_448));
    }

    #[test]
    fn maximum_registry_and_retry_limit() {
        let mut w = super::super::work::ServiceWork::new();
        let n = 1u128 << 64;
        w.installations = n;
        let m = w.mining_bound(u64::MAX);
        assert_eq!(m.searches, 4 * (2 * n - 1));
        assert_eq!(m.nonce_tests, 279_969_792 * (2 * n - 1));
        assert_eq!(m.commands, 2 * m.searches + m.nonce_tests);
        assert_eq!(m.input_bytes, 68_755 * m.searches + 93 * m.nonce_tests);
        assert_eq!(m.output_bytes, 32 * m.searches + 64 * m.nonce_tests);
        assert_eq!(m.rate_blocks, 506 * m.searches + m.nonce_tests);
    }
}
