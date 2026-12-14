#![cfg(feature = "transcript-audit")]

use algebra::{AbstractExtensionField, Goldilocks as F, GoldilocksExtension4 as E};
use helper::classical_transcript::{ClassicalTranscript, audit};
use std::sync::{Arc, Mutex};

/// Synthetic wire data only. The companion Lean check consumes the actual
/// SHAKE input, including vector lengths, frame labels and field byte order.
#[test]
fn lift_stage_frames() {
    let captured = Arc::new(Mutex::new(Vec::new()));
    let output = captured.clone();
    let _guard = audit::observe(move |input| output.lock().unwrap().push(input.to_vec())).unwrap();
    let mut transcript = ClassicalTranscript::new(b"stage wire", &[7; 64]);
    let cells = |n: usize, start: usize| (start..start + n).map(F::from).collect::<Vec<_>>();
    let rows = vec![
        vec![
            vec![cells(4, 1), cells(4, 9)],
            vec![cells(8, 17), cells(8, 25)],
        ],
        vec![vec![cells(251, 0x1020304050607000)]],
    ];
    let crosses = vec![
        vec![
            E::from_base_fn(|i| F::from(100 + i)),
            E::from_base_fn(|i| F::from(200 + i)),
        ],
        vec![],
    ];
    transcript
        .append_message(b"LiftWHIR deferred row evals v1", &rows)
        .unwrap();
    transcript
        .append_message(b"LiftWHIR deferred cross evals v1", &crosses)
        .unwrap();
    transcript.challenge_bytes(b"probe", &mut [0; 8]);
    let snapshots = captured.lock().unwrap();
    assert_eq!(snapshots.len(), 1);
    let bytes = &snapshots[0];
    assert!(bytes.windows(3).any(|b| b == [251, 251, 0]));
    println!("LIFT_STAGE_BYTES={bytes:?}");
}
