//! Binary receipts for the standalone cross-language checker. The public
//! fixture is deterministic. Keep the prover outside the observation scope
//! so its full tree and its challenge reads never enter the verifier log.
//!
//! PRSLOG01 starts with two bytes (rotation, chunked). H carries a u64
//! length, the hash input and a 64-byte digest. P carries a u64 length and
//! the exact bincode proof. X carries a 64-byte address and eight bytes
//! consumed by the XOF reader, including rejected candidates. Z ends the run.

use super::*;
use pcs::utils::hash::audit::{ObservationGuard, observe_with_shake_inputs};
use std::{
    cell::RefCell,
    fs::File,
    io::{BufWriter, Write},
    sync::{Arc, Mutex},
};

type Sink = Arc<Mutex<BufWriter<File>>>;

// The verifier advances its tape on the calling thread. Parallel weight
// preparation writes through the process-wide hash observer below.
thread_local! {
    static WORDS: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

pub(super) fn word(name: Digest512, bytes: [u8; 8]) {
    WORDS.with_borrow(|slot| {
        if let Some(sink) = slot {
            let mut log = sink.lock().unwrap();
            log.write_all(b"X").unwrap();
            log.write_all(name.as_ref()).unwrap();
            log.write_all(&bytes).unwrap();
        }
    });
}

fn observe(sink: &Sink) -> ObservationGuard {
    let sink = Arc::clone(sink);
    observe_with_shake_inputs(
        |_| {},
        move |input, digest| {
            let mut log = sink.lock().unwrap();
            log.write_all(b"H").unwrap();
            log.write_all(&(input.len() as u64).to_le_bytes()).unwrap();
            log.write_all(input).unwrap();
            log.write_all(digest.as_ref()).unwrap();
        },
    )
    .unwrap()
}

pub(crate) fn run() {
    let mut args = std::env::args_os().skip(2);
    let lift = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("switching") => false,
        Some("rotation") => true,
        _ => panic!("expected switching or rotation"),
    };
    let mode = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("direct") => Binding::Direct,
        Some("chunked") => Binding::Chunked,
        _ => panic!("expected direct or chunked"),
    };
    let path = args.next().expect("missing output path");
    let material = args.next();
    assert!(args.next().is_none());
    let mut log = BufWriter::new(File::create_new(path).unwrap());
    log.write_all(b"PRSLOG01").unwrap();
    log.write_all(&[lift as u8, matches!(mode, Binding::Chunked) as u8])
        .unwrap();
    let sink = Arc::new(Mutex::new(log));
    let setup = {
        let _guard = observe(&sink);
        setup::load(lift, material.as_deref().map(std::path::Path::new))
            .expect("invalid projected setup")
    };
    let (root, weights, targets, proof) = fixture(&setup, mode);
    let cfg = bincode::config::standard();
    let bytes = bincode::serde::encode_to_vec(&proof, cfg).unwrap();
    let (decoded, used): (Proof, usize) = bincode::serde::decode_from_slice(&bytes, cfg).unwrap();
    assert_eq!(used, bytes.len());
    {
        let mut log = sink.lock().unwrap();
        log.write_all(b"P").unwrap();
        log.write_all(&(used as u64).to_le_bytes()).unwrap();
        log.write_all(&bytes).unwrap();
    }
    {
        let _guard = observe(&sink);
        WORDS.set(Some(Arc::clone(&sink)));
        let prepared = mode.prepare(&weights);
        assert!(verify(&setup, &root, &prepared, &targets, &decoded));
        WORDS.set(None);
    }
    let mut log = sink.lock().unwrap();
    log.write_all(b"Z").unwrap();
    log.flush().unwrap();
}
