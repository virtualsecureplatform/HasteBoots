//! Check the public API at the cutoffs used in the Lean registry proof.
//! These are deterministic replay fixtures, including the zero key.

use algebra::{Field, Goldilocks};
use pcs::v13::{
    ResourceWeights, WeightedCost,
    rows::{BatchSession, PublicKey, RunStatus},
};
use rand::{SeedableRng, rngs::StdRng};

const RECORD: usize = 1458 * 8;
const DEBIT: u128 = 110_580_000_000_003;
type Batch<'a> = BatchSession<'a, StdRng, StdRng>;

fn key() -> PublicKey {
    let row = std::array::from_fn(|_| vec![Goldilocks::new(0); 1024]);
    PublicKey::new(vec![row.clone(); 728 * 16], vec![row; 13]).unwrap()
}

fn rng(stream: u64) -> StdRng {
    StdRng::seed_from_u64(stream)
}

fn client(input: &[u8], indexed: bool, balance: u128) -> Batch<'_> {
    if indexed {
        let bank = (0..input.len() / RECORD)
            .map(|i| rng(20 + i as u64))
            .collect();
        key().batch_indexed(rng(10), balance, bank, input).unwrap()
    } else {
        key()
            .batch_serial(rng(10), balance, rng(20), input)
            .unwrap()
    }
}

fn small(amount: &WeightedCost) -> u128 {
    assert_eq!(amount.high, 0);
    amount.low
}

fn check_receipt(
    batch: &Batch<'_>,
    slots: usize,
    calls: u128,
    decoded: u128,
    prepaid: u128,
    sent: u128,
    received: u128,
) {
    let bill = batch.measurement().unwrap();
    let ticks = bill.ticks();
    assert_eq!((ticks.steps, ticks.keys, ticks.calls), (0, 0, calls));
    assert_eq!((bill.decoded(), bill.prepaid()), (decoded, prepaid));
    let bytes = bill.payload().as_ref().unwrap();
    assert_eq!(
        (small(&bytes.sent), small(&bytes.received)),
        (sent, received)
    );
    let reserve = 13_122 * decoded + 3 * received;
    let control = (RECORD * slots) as u128 + decoded + sent + received + reserve;
    assert_eq!(small(&batch.controller_reserve().unwrap()), reserve);
    assert_eq!(small(&batch.program_cost().unwrap()), control + prepaid);

    // The weighted quote includes setup once. It does not add prepaid credits.
    let weights = ResourceWeights {
        slot: 11,
        ..Default::default()
    };
    let price = batch.session_cost(&weights).unwrap();
    let setup = slots as u128 * 11;
    assert_eq!(small(&price.controller), control);
    assert_eq!(small(&price.service), setup);
    assert_eq!(small(&price.total), control + setup);
}

fn check_execution(batch: &Batch<'_>, grants: u128) {
    let rates = ResourceWeights {
        slot: 19,
        ..Default::default()
    };
    let base = batch.session_cost(&rates).unwrap();
    let program = batch.program_cost().unwrap();
    let quote = batch.execution_cost(&rates, 17, 113).unwrap();
    let extra = 17 * grants + 113;
    assert_eq!(quote.grants, grants);
    assert_eq!(small(&quote.overhead), extra);
    assert_eq!(small(&quote.program), small(&program) + extra);
    assert_eq!(
        small(&quote.session.controller),
        small(&base.controller) + extra
    );
    assert_eq!(small(&quote.session.service), small(&base.service));
    assert_eq!(small(&quote.session.total), small(&base.total) + extra);
}

fn pending(batch: &Batch<'_>) -> Vec<u8> {
    let proof = &batch.state().unwrap().pending().unwrap().proof;
    let encoded = proof.to_bytes().unwrap();
    assert_eq!(Some(encoded.len()), proof.payload_size());
    assert!((100_140..=532_009).contains(&encoded.len()));
    encoded
}

#[test]
#[ignore = "runs two full records per replay on both private stream layouts"]
fn two_pairs_preserve_streams_and_invoice_across_grants() {
    let mut input = vec![0_u8; 2 * RECORD];
    input[..8].copy_from_slice(&1_u64.to_le_bytes());
    input[RECORD + 729 * 8..RECORD + 730 * 8].copy_from_slice(&2_u64.to_le_bytes());
    for indexed in [false, true] {
        let mut split = client(&input, indexed, 2 * DEBIT);
        check_execution(&split, 0);
        assert!(matches!(split.advance(0), RunStatus::Running));
        check_receipt(&split, 2, 0, 0, 0, 0, 0);
        check_execution(&split, 1);
        assert!(matches!(split.advance(1), RunStatus::Running));
        check_receipt(&split, 2, 1, 1, 2, 11_664, 6_112);
        assert!(matches!(split.advance(1), RunStatus::Running));
        let first = pending(&split).len() as u128;
        check_receipt(&split, 2, 2, 2, 2, 11_664, 11_944 + first);
        check_execution(&split, 3);
        assert!(matches!(split.advance(1), RunStatus::Running));
        assert_eq!(split.state().unwrap().accepted(), 1);
        assert!(!split.state().unwrap().complete());
        assert!(split.state().unwrap().pending().is_none());
        check_receipt(&split, 2, 3, 3, DEBIT, 29_160 + first, 11_945 + first);
        assert!(matches!(split.advance(2), RunStatus::Running));
        let second = pending(&split);
        let total = first + second.len() as u128;
        check_receipt(&split, 2, 5, 5, DEBIT + 2, 40_824 + first, 23_889 + total);
        assert!(matches!(split.advance(1), RunStatus::Running));
        assert!(split.state().unwrap().complete());
        assert_eq!(split.state().unwrap().accepted(), 2);
        assert_eq!(split.remaining(), 0);
        let sent = 58_320 + total;
        let received = 23_890 + total;
        check_receipt(&split, 2, 6, 6, 2 * DEBIT, sent, received);
        check_execution(&split, 6);
        let completed = 2 * (DEBIT + 127_973) + 5 * total;
        assert_eq!(small(&split.program_cost().unwrap()), completed);
        for grant in [1, 0, u128::MAX] {
            assert!(matches!(split.advance(grant), RunStatus::Halted));
            assert_eq!(small(&split.program_cost().unwrap()), completed + 13_123);
        }
        check_execution(&split, 9);
        drop(split);

        // Reach the same pending proof in a single uninterrupted advance.
        let mut replay = client(&input, indexed, 2 * DEBIT);
        assert!(matches!(replay.advance(5), RunStatus::Running));
        assert_eq!(pending(&replay), second);
        assert!(matches!(replay.advance(u128::MAX), RunStatus::Halted));
        assert!(replay.state().unwrap().complete());
        assert_eq!(replay.state().unwrap().accepted(), 2);
        check_receipt(&replay, 2, 6, 7, 2 * DEBIT, sent, received);
        check_execution(&replay, 2);
    }
}

#[test]
#[ignore = "constructs full registered keys and prepares a proof before denial"]
fn batch_admission_empty_and_final_denial() {
    let input = vec![0_u8; RECORD];
    assert!(
        key()
            .batch_indexed(rng(10), DEBIT, Vec::<StdRng>::new(), &input)
            .is_none()
    );
    assert!(
        key()
            .batch_serial(rng(10), DEBIT, rng(20), &input[1..])
            .is_none()
    );

    let mut empty = client(&[], true, 0);
    assert!(empty.state().unwrap().complete());
    check_receipt(&empty, 0, 0, 0, 0, 0, 0);
    assert!(matches!(empty.advance(u128::MAX), RunStatus::Halted));
    check_receipt(&empty, 0, 0, 1, 0, 0, 0);
    check_execution(&empty, 1);
    drop(empty);

    let mut denied = client(&input, false, DEBIT - 1);
    assert!(matches!(denied.advance(2), RunStatus::Running));
    let bytes = pending(&denied).len() as u128;
    for grant in [1, u128::MAX] {
        assert!(matches!(denied.advance(grant), RunStatus::Denied));
        assert!(denied.state().is_none());
        assert_eq!(denied.remaining(), DEBIT - 3);
        check_receipt(&denied, 1, 3, 3, 2, 29_160 + bytes, 11_944 + bytes);
    }
    check_execution(&denied, 3);
}

#[cfg(panic = "unwind")]
#[test]
#[ignore = "checks interrupted and failed local preparation on full registered keys"]
fn a_failed_draw_and_an_interruption_have_distinct_receipts() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    struct Forced<'a> {
        calls: &'a std::cell::Cell<u32>,
        interrupt: bool,
    }
    impl rand::CryptoRng for Forced<'_> {}
    impl rand::RngCore for Forced<'_> {
        fn next_u64(&mut self) -> u64 {
            self.calls.set(self.calls.get() + 1);
            assert!(!self.interrupt, "interrupted private source");
            u64::MAX
        }
        fn next_u32(&mut self) -> u32 {
            unreachable!()
        }
        fn fill_bytes(&mut self, _: &mut [u8]) {
            unreachable!()
        }
    }

    let input = vec![0; RECORD];
    for indexed in [false, true] {
        for interrupt in [false, true] {
            let calls = std::cell::Cell::new(0);
            let prover = Forced {
                calls: &calls,
                interrupt,
            };
            let mut batch = if indexed {
                key().batch_indexed(rng(10), DEBIT, vec![prover], &input)
            } else {
                key().batch_serial(rng(10), DEBIT, prover, &input)
            }
            .unwrap();
            assert!(matches!(batch.advance(1), RunStatus::Running));
            assert_eq!(batch.remaining(), DEBIT - 2);
            assert_eq!(batch.state().unwrap().accepted(), 0);
            assert_eq!(batch.measurement().unwrap().prepaid(), 2);
            let run = catch_unwind(AssertUnwindSafe(|| batch.advance(2)));

            if interrupt {
                let Err(reason) = run else {
                    panic!("expected the RNG panic")
                };
                assert_eq!(
                    reason.downcast_ref::<&str>(),
                    Some(&"interrupted private source")
                );
                assert_eq!(calls.get(), 1);
                for grant in [0, 1, u128::MAX] {
                    assert!(matches!(batch.advance(grant), RunStatus::Interrupted));
                    assert!(matches!(batch.status(), RunStatus::Interrupted));
                    assert!(batch.state().is_none());
                    assert_eq!(batch.remaining(), 0);
                    assert!(batch.measurement().is_none());
                    assert!(batch.resources().is_none());
                    assert!(batch.controller_reserve().is_none());
                    assert!(batch.program_cost().is_none());
                    assert!(
                        batch
                            .execution_cost(&ResourceWeights::default(), 17, 113)
                            .is_none()
                    );
                    assert!(batch.session_cost(&ResourceWeights::default()).is_none());
                }
                assert_eq!(calls.get(), 1);
            } else {
                assert!(matches!(run, Ok(RunStatus::Halted)));
                assert!(matches!(batch.advance(u128::MAX), RunStatus::Halted));
                assert_eq!(calls.get(), 6);
                let state = batch.state().unwrap();
                assert_eq!(state.accepted(), 0);
                assert!(!state.complete());
                assert!(state.pending().is_none());
                assert_eq!(batch.remaining(), DEBIT - 2);
                let receipt = batch.measurement().unwrap();
                assert_eq!(receipt.prepaid(), 2);
                assert_eq!((receipt.ticks().calls, receipt.decoded()), (2, 3));
                assert!(batch.program_cost().is_some());
                assert!(batch.session_cost(&ResourceWeights::default()).is_some());
            }
        }
    }
}
