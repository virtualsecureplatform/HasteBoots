//! Canonical lookup replay suffix of the registered transcript.
//! The caller separates the public frames before reading the suffix.

const LABEL: &[u8; 28] = b"HasteBoots v13 lookup replay";
const CHUNK: usize = 65_536;
const HEADER: usize = 1 + 8 + LABEL.len() + 8;

/// Size of WhirHonestNativeFrames.splitBytes after TranscriptFrame.encodeMany.
/// Empty input still carries one labeled frame.
pub fn encoded_len(n: usize) -> Option<usize> {
    n.checked_add(HEADER.checked_mul(1 + n.saturating_sub(1) / CHUNK)?)
}

/// Append directly to the public prefix. Failure leaves the prefix intact.
pub fn append(prefix: &mut Vec<u8>, mut replay: &[u8]) -> Option<()> {
    prefix.try_reserve_exact(encoded_len(replay.len())?).ok()?;
    loop {
        let (part, tail) = replay.split_at(replay.len().min(CHUNK));
        prefix.push(1);
        prefix.extend_from_slice(&(LABEL.len() as u64).to_le_bytes());
        prefix.extend_from_slice(LABEL);
        prefix.extend_from_slice(&(part.len() as u64).to_le_bytes());
        prefix.extend_from_slice(part);
        if tail.is_empty() {
            return Some(());
        }
        replay = tail;
    }
}

/// Validate canonical splits before returning borrowed payload slices.
/// Only the last frame may be short. Only a sole frame may be empty.
pub fn read(bytes: &[u8]) -> Option<impl Iterator<Item = &[u8]> + Clone> {
    if bytes.is_empty() {
        return None;
    }
    let frames = bytes.chunks(CHUNK + HEADER);
    for (i, frame) in frames.clone().enumerate() {
        let (header, data) = frame.split_at_checked(HEADER)?;
        if (i > 0 && data.is_empty())
            || header[0] != 1
            || header[1..9] != (LABEL.len() as u64).to_le_bytes()
            || &header[9..HEADER - 8] != LABEL
            || header[HEADER - 8..] != (data.len() as u64).to_le_bytes()
        {
            return None;
        }
    }
    Some(frames.map(|f| &f[HEADER..]))
}

use super::body::{Fields, Hash};
pub use super::kernel::{Collector, ReplayStep, replay_limit};
use super::kernel::{Record, replay_record};

struct Payload<'a, I> {
    frames: I,
    current: &'a [u8],
    left: usize,
}

impl<'a, I: Iterator<Item = &'a [u8]>> Record<usize, Vec<u8>> for Payload<'a, I> {
    fn empty(&self) -> bool {
        self.left == 0
    }

    fn take(mut self, n: usize) -> Option<(Self, Vec<u8>)> {
        self.left = self.left.checked_sub(n)?;
        let mut answer = Vec::new();
        answer.try_reserve_exact(n).ok()?;
        while answer.len() < n {
            if self.current.is_empty() {
                self.current = self.frames.next()?;
            }
            let (part, rest) = self
                .current
                .split_at(self.current.len().min(n - answer.len()));
            answer.extend_from_slice(part);
            self.current = rest;
        }
        Some((self, answer))
    }
}

impl Fields {
    /// Replay WhirHonestNativeRecord.readBack after checking the public
    /// binding prefix. The verifier supplies that prefix and the continuation.
    /// Widths are zero for start, the requested count for read and 64 for hash.
    /// Returned roots and answers are untrusted until checked by the verifier.
    pub fn read_back<T, S: Collector<usize, Vec<u8>, T>>(
        &self,
        public: &[u8],
        budget: u64,
        build: impl FnOnce(&[Hash; 4]) -> S,
    ) -> (Option<([Hash; 4], T)>, u64) {
        let Some(suffix) = self.prefix.strip_prefix(public) else {
            return (None, budget);
        };
        let Some(mut frames) = read(suffix) else {
            return (None, budget);
        };
        // All four digests lie in the first chunk of a canonical record.
        let Some((head, current)) = frames.next().and_then(|b| b.split_at_checked(256)) else {
            return (None, budget);
        };
        let mut roots = [[0; 64]; 4];
        for (root, bytes) in roots.iter_mut().zip(head.chunks_exact(64)) {
            root.copy_from_slice(bytes);
        }
        let left = suffix.len() - HEADER * suffix.len().div_ceil(CHUNK + HEADER) - 256;
        let payload = Payload {
            frames,
            current,
            left,
        };
        let (answer, remaining) = replay_record(payload, build(&roots), budget);
        (answer.map(|x| (roots, x)), remaining)
    }
}
