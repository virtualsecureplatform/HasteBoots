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
        assert!(matches!(split.advance(0), RunStatus::Running));
        check_receipt(&split, 2, 0, 0, 0, 0, 0);
        assert!(matches!(split.advance(1), RunStatus::Running));
        check_receipt(&split, 2, 1, 1, 2, 11_664, 6_112);
        assert!(matches!(split.advance(1), RunStatus::Running));
        let first = pending(&split).len() as u128;
        check_receipt(&split, 2, 2, 2, 2, 11_664, 11_944 + first);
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
        let completed = 2 * (DEBIT + 127_973) + 5 * total;
        assert_eq!(small(&split.program_cost().unwrap()), completed);
        for grant in [1, 0, u128::MAX] {
            assert!(matches!(split.advance(grant), RunStatus::Halted));
            assert_eq!(small(&split.program_cost().unwrap()), completed + 13_123);
        }
        drop(split);

        // Reach the same pending proof in a single uninterrupted advance.
        let mut replay = client(&input, indexed, 2 * DEBIT);
        assert!(matches!(replay.advance(5), RunStatus::Running));
        assert_eq!(pending(&replay), second);
        assert!(matches!(replay.advance(u128::MAX), RunStatus::Halted));
        assert!(replay.state().unwrap().complete());
        assert_eq!(replay.state().unwrap().accepted(), 2);
        check_receipt(&replay, 2, 6, 7, 2 * DEBIT, sent, received);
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
}
