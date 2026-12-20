//! Standard registered client. This fixture uses a zero test key to exercise
//! the protocol. Supply trusted key material and ciphertexts in an application.

use algebra::{Field, Goldilocks};
use pcs::v13::{
    ResourceWeights,
    rows::{PublicKey, RunStatus},
};
use rand::{SeedableRng, rngs::StdRng};

fn main() {
    let row = std::array::from_fn(|_| vec![Goldilocks::new(0); 1024]);
    let key = PublicKey::new(vec![row.clone(); 728 * 16], vec![row; 13]).unwrap();

    // Each record contains two arrays of 729 little-endian field words.
    let mut pair = [0_u64; 1458];
    pair[0] = 1;
    pair[729] = 2;
    let input: Vec<_> = pair.into_iter().flat_map(u64::to_le_bytes).collect();
    let salts = StdRng::from_os_rng();
    let prover = StdRng::from_os_rng();
    let balance = 2 + 110_580_000_000_001;
    let mut batch = if std::env::args().nth(1).as_deref() == Some("--indexed") {
        key.batch_indexed(salts, balance, vec![prover], &input)
    } else {
        key.batch_serial(salts, balance, prover, &input)
    }
    .expect("check the record size and stream count");

    // Register and prepare. Save a copy for the application, but do not
    // consume it until this slot has a positive verification decision.
    assert!(matches!(batch.advance(2), RunStatus::Running));
    let pending = batch
        .state()
        .unwrap()
        .pending()
        .expect("preparation failed");
    let output = *pending.output.words();
    let bytes = pending.proof.payload_size().unwrap() as u128;
    assert_eq!(batch.state().unwrap().accepted(), 0);
    let traffic = batch.measurement().unwrap().payload().as_ref().unwrap();
    assert_eq!(traffic.sent.low, 11_664);
    assert_eq!(traffic.received.low, 11_944 + bytes);

    // Exactly three calls complete the batch. Observing halt takes a
    // separate decode. An invalid input can also cause a halt.
    assert!(matches!(batch.advance(1), RunStatus::Running));
    let state = batch.state().expect("no final client state");
    assert!(state.complete());
    assert_eq!(state.accepted(), 1);
    assert_eq!(batch.remaining(), 0);
    let completed = 127_973 + 5 * bytes;
    assert_eq!(batch.program_cost().unwrap().low, completed + balance);
    assert!(matches!(batch.advance(1), RunStatus::Halted));
    println!(
        "Verified a {bytes}-byte proof. The first output word is {}.",
        output[0]
    );

    let receipt = batch.measurement().unwrap();
    assert_eq!(receipt.decoded(), 4);
    assert_eq!(receipt.ticks().calls, 3);
    assert_eq!(receipt.prepaid(), balance);
    let payload = receipt.payload().as_ref().unwrap();
    assert_eq!((payload.sent.high, payload.received.high), (0, 0));
    assert_eq!(payload.sent.low, 29_160 + bytes);
    assert_eq!(payload.received.low, 11_945 + bytes);
    let reserve = batch.controller_reserve().unwrap();
    assert_eq!(reserve.high, 0);
    assert_eq!(reserve.low, 13_122 * 4 + 3 * payload.received.low);
    let client = input.len() as u128
        + receipt.decoded()
        + payload.sent.low
        + payload.received.low
        + reserve.low;
    assert_eq!(client, completed + 13_123);
    let program = batch.program_cost().unwrap();
    assert_eq!((program.high, program.low), (0, client + balance));

    // Example weights. Each private word and SHAKE rate block costs one
    // unit. Unselected operations have weight zero in this quote.
    let weights = ResourceWeights {
        private_word: 1,
        rate_block: 1,
        ..Default::default()
    };
    let quote = batch.session_cost(&weights).unwrap();
    assert_eq!((quote.controller.high, quote.controller.low), (0, client));
    assert_eq!(quote.service.high, 0);
    assert_eq!(
        (quote.total.high, quote.total.low),
        (0, client + quote.service.low)
    );
    println!(
        "The program used {} units including remote credits.",
        program.low
    );
    println!(
        "Weighted session quote of {} units includes {client} controller units.",
        quote.total.low
    );
    // The caller made three grants of 2, 1 and 1. Price each entry at
    // 17 units and supply 113 units of external work for this example.
    let execution = batch.execution_cost(&weights, 17, 113).unwrap();
    let overhead = 3 * 17 + 113;
    assert_eq!(execution.grants, 3);
    assert_eq!(
        (execution.overhead.high, execution.overhead.low),
        (0, overhead)
    );
    assert_eq!(execution.program.low, program.low + overhead);
    assert_eq!(execution.session.controller.low, client + overhead);
    assert_eq!(execution.session.service.low, quote.service.low);
    assert_eq!(execution.session.total.low, quote.total.low + overhead);
    println!(
        "Including {overhead} host units, the weighted execution costs {} units.",
        execution.session.total.low
    );
}
