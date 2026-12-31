use super::Digest512;
use std::{
    cell::RefCell,
    fs::File,
    io::{BufWriter, Write},
    sync::{Arc, Mutex},
};

type Sink = Arc<Mutex<BufWriter<File>>>;

// The verifier advances its tape on the calling thread. Parallel weight
// preparation writes through a separate process-wide hash observer.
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
