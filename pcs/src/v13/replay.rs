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
    if !super::kernel::valid_replay(bytes) {
        return None;
    }
    Some(bytes.chunks(CHUNK + HEADER).map(|frame| &frame[HEADER..]))
}

use super::body::{Fields, Hash};
use super::kernel::{AnswerBuffer, replay_payload};
pub use super::kernel::{Collector, Phases, ReplayStep, Sampler, replay_limit};
pub use super::kernel::{
    FoldValues, GoldReads, GoldRequest, RowFolds, ScalarReplay, ScalarValue, gold_word,
};

struct FallibleBuffer;

impl AnswerBuffer for FallibleBuffer {
    fn reserve(&self, n: usize) -> Option<Vec<u8>> {
        let mut answer = Vec::new();
        answer.try_reserve_exact(n).ok()?;
        Some(answer)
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
        let Some((suffix, roots)) = super::kernel::open_replay(&self.prefix, public) else {
            return (None, budget);
        };
        let (answer, remaining) = replay_payload(suffix, FallibleBuffer, build(&roots), budget);
        (answer.map(|x| (roots, x)), remaining)
    }
}

pub use super::kernel::{Entry, Monitor, PhaseLog, PhaseMachine};

impl PhaseLog for Vec<Entry> {
    fn record(mut self, query: super::native::Query, answer: Vec<u8>) -> Option<Self> {
        self.try_reserve(1).ok()?;
        Some(super::kernel::push_log(self, query, answer))
    }
}

/// Record the registered scalar challenge from an unprepared transcript.
/// The receipt is present only after four words have been accepted.
pub fn scalar_request(input: Vec<u8>, label: &[u8], fuel: usize) -> Option<GoldRequest> {
    super::kernel::gold_scalar(input, include_bytes!("scalar.bin"), label, fuel)
}

/// Recover the scalar and updated transcript from untrusted replies.
/// A successful replay returning None means the request exhausted its trial fuel.
pub fn scalar_replay(input: Vec<u8>, label: Vec<u8>, fuel: usize) -> Option<ScalarReplay> {
    super::kernel::scalar_replay(input, include_bytes!("scalar.bin"), label, fuel)
}

/// Replay consecutive registered row-fold coefficients using one command budget.
/// A suspended scalar suspends the entire sequence.
pub fn row_folds(input: Vec<u8>, count: usize, fuel: usize) -> Option<RowFolds<'static>> {
    super::kernel::row_folds(include_bytes!("scalar.bin"), input, count, fuel)
}

pub use super::kernel::{
    DrawPlan, ScalarChain, StagePlan, StageWrite, VeilPlan, VeilSource, VeilWords,
    masked_rotation_stage, masked_switching_stage, rotation_stage, stage_plan, switching_stage,
    typed_stage_plan,
};

/// Replay a scalar schedule with a shared transcript and command budget.
pub fn scalar_chain<P: DrawPlan>(input: Vec<u8>, fuel: usize, plan: P) -> ScalarChain<'static, P> {
    super::kernel::scalar_chain(include_bytes!("scalar.bin"), input, fuel, plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    struct Reject<'a>(&'a Cell<usize>);
    impl AnswerBuffer for Reject<'_> {
        fn reserve(&self, n: usize) -> Option<Vec<u8>> {
            assert_eq!(n, 1);
            self.0.set(self.0.get() + 1);
            None
        }
    }

    struct Read(usize);
    impl Collector<usize, Vec<u8>, ()> for Read {
        fn step(self) -> ReplayStep<Self, usize, ()> {
            let n = self.0;
            ReplayStep::Need(self, n)
        }
        fn resume(self, _: Vec<u8>) -> Self {
            panic!("failed reads must not resume the collector")
        }
    }

    #[test]
    fn reservation_failure_is_charged_once() {
        let mut bytes = Vec::new();
        append(&mut bytes, &[0; 257]).unwrap();
        let calls = Cell::new(0);
        let run = |n, b| replay_payload(&bytes, Reject(&calls), Read(n), b);
        assert_eq!(run(1, 0), (None, 0));
        assert_eq!(run(usize::MAX, 9), (None, 8));
        assert_eq!(calls.get(), 0);
        assert_eq!(run(1, 9), (None, 8));
        assert_eq!(calls.get(), 1);
    }
}

/// Fold a native rotation bank and mask its result before replay.
pub fn rotation_from_rows(
    rows: [Vec<super::fold::Cell>; 186],
    query: &[super::fold::Weights],
    pads: &[u64; 744],
) -> Option<StagePlan> {
    Some(masked_rotation_stage(super::fold::bank(rows, query)?, pads))
}

/// Fold a native switching bank and mask its result before replay.
pub fn switching_from_rows(
    rows: [Vec<super::fold::Cell>; 25],
    query: &[super::fold::Weights],
    pads: &[u64; 100],
) -> Option<StagePlan> {
    Some(masked_switching_stage(
        super::fold::bank(rows, query)?,
        pads,
    ))
}
