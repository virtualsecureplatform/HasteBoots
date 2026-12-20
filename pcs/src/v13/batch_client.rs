//! A closed client for a sequence of registered pairs. The immutable input
//! is the advice already charged to the measured program. A decision is
//! required before the next slot can be reached.
use super::{
    Command, Inputs,
    body::Fields,
    clock::{Instruction, Machine, Request, Resume},
    control::Response,
    retained::{Pair, RegisteredRequest},
    transport::{self, Bounded, Decode},
};

const PAIR_BYTES: usize = 8 * 1458;

#[derive(Clone, Copy)]
pub struct Position<'a> {
    slot: usize,
    rest: &'a [u8],
}

enum Phase {
    Register,
    Prepare,
    Submit(Box<RegisteredRequest<Fields>>),
    Failed,
}

/// State of the standard measured batch client. The active proof is kept
/// only between preparation and submission.
pub struct BatchState<'a> {
    at: Position<'a>,
    phase: Phase,
}

impl<'a> BatchState<'a> {
    pub(crate) fn begin(input: &'a [u8]) -> Self {
        Self {
            at: Position {
                slot: 0,
                rest: input,
            },
            phase: Phase::Register,
        }
    }

    /// Length of the prefix verified successfully so far.
    pub fn accepted(&self) -> usize {
        self.at.slot
    }

    /// Every input record has been consumed and positively verified.
    pub fn complete(&self) -> bool {
        match self.phase {
            Phase::Register => self.at.rest.is_empty(),
            _ => false,
        }
    }

    /// View the local result before the next instruction submits it.
    pub fn pending(&self) -> Option<&RegisteredRequest<Fields>> {
        match &self.phase {
            Phase::Submit(request) => Some(request),
            _ => None,
        }
    }
}

impl<'a> Position<'a> {
    fn enter(self, phase: Phase) -> BatchState<'a> {
        BatchState { at: self, phase }
    }

    fn advance(self) -> BatchState<'a> {
        if self.rest.len() < PAIR_BYTES || self.slot == usize::MAX {
            return self.enter(Phase::Failed);
        }
        let at = Self {
            slot: self.slot + 1,
            rest: self.rest.split_at(PAIR_BYTES).1,
        };
        at.enter(Phase::Register)
    }
}

impl<'a, Q> Machine<Q, Request<Position<'a>>> for BatchState<'a> {
    fn decode(&self) -> Instruction<Self, Q, Request<Position<'a>>> {
        let at = self.at;
        match &self.phase {
            Phase::Register => {
                if at.rest.len() < PAIR_BYTES {
                    return Instruction::Halt;
                }
                let Some((words, _)) = Inputs::take::<Bounded>(at.rest) else {
                    return Instruction::Halt;
                };
                let Some(pair) = Pair::new(words) else {
                    return Instruction::Halt;
                };
                let cmd = Box::new(Command::Register(pair));
                Instruction::Issue(Request::Execute(at, at.slot, cmd))
            }
            Phase::Prepare => Instruction::Issue(Request::Prepare(at, at.slot)),
            Phase::Submit(msg) => {
                let Some((words, _)) = Inputs::take::<Bounded>(at.rest) else {
                    return Instruction::Halt;
                };
                let Some(size) = msg.proof.payload_size() else {
                    return Instruction::Halt;
                };
                if size > isize::MAX as usize {
                    return Instruction::Halt;
                }
                let Some(bytes) = transport::fields_bytes(&msg.proof, size) else {
                    return Instruction::Halt;
                };
                Instruction::Issue(Request::Submit(
                    at,
                    at.slot,
                    Box::new(words),
                    Box::new(*msg.output.words()),
                    bytes,
                ))
            }
            Phase::Failed => Instruction::Halt,
        }
    }
}

impl<'a, D> Resume<BatchState<'a>, D> for Position<'a> {
    fn read(self, _: Vec<u8>) -> BatchState<'a> {
        self.enter(Phase::Failed)
    }

    fn response(self, reply: Response<'_, D>) -> BatchState<'a> {
        match reply {
            Response::Issued(_, _) => self.enter(Phase::Prepare),
            Response::Decision(true) => self.advance(),
            _ => self.enter(Phase::Failed),
        }
    }

    fn prepared(self, proof: Option<RegisteredRequest<Fields>>) -> BatchState<'a> {
        match proof {
            Some(msg) => self.enter(Phase::Submit(Box::new(msg))),
            None => self.enter(Phase::Failed),
        }
    }
}

/// Structural admission of fixed-width records before installation.
pub(crate) fn width(pairs: &[u8]) -> Option<usize> {
    if pairs.len() % PAIR_BYTES == 0 {
        Some(pairs.len() / PAIR_BYTES)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v13::native::ClaimedOutput;

    fn decode<'a>(
        state: &BatchState<'a>,
    ) -> Instruction<BatchState<'a>, (), Request<Position<'a>>> {
        state.decode()
    }

    #[test]
    fn complete_requires_all_registered_records() {
        assert_eq!(width(&[]), Some(0));
        assert_eq!(width(&[0; PAIR_BYTES + 1]), None);
        let mut input = vec![0; 2 * PAIR_BYTES];
        input[0..8].copy_from_slice(&0x1112_1314_1516_1718_u64.to_le_bytes());
        input[PAIR_BYTES - 8..PAIR_BYTES].copy_from_slice(&17_u64.to_le_bytes());
        input[PAIR_BYTES..PAIR_BYTES + 8].copy_from_slice(&42_u64.to_le_bytes());
        assert_eq!(width(&input), Some(2));
        let state = BatchState::begin(&input);
        assert!(!state.complete());
        let Instruction::Issue(Request::Execute(reg, 0, cmd)) = decode(&state) else {
            panic!("expected registration")
        };
        let Command::Register(pair) = *cmd else {
            panic!()
        };
        assert_eq!(pair.words()[0], 0x1112_1314_1516_1718);
        assert_eq!(pair.words()[1457], 17);
        let next = reg.response(Response::Issued([0; 32], &()));
        let Instruction::Issue(Request::Prepare(local, 0)) = decode(&next) else {
            panic!("expected preparation")
        };
        let msg = RegisteredRequest {
            output: ClaimedOutput::new([11; 729]).unwrap(),
            proof: Fields::from_bytes(&[0; 5682]).unwrap(),
        };
        let ready = Resume::<_, ()>::prepared(local, Some(msg));
        assert!(ready.pending().is_some());
        let Instruction::Issue(Request::Submit(sent, 0, words, out, proof)) = decode(&ready) else {
            panic!("expected a byte submission")
        };
        assert_eq!(*words, *pair.words());
        assert_eq!(*out, [11; 729]);
        assert_eq!(proof, [0; 5682]);
        let second = sent.response(Response::<()>::Decision(true));
        assert_eq!(second.accepted(), 1);
        assert!(!second.complete());
        let Instruction::Issue(Request::Execute(tag, 1, cmd)) = decode(&second) else {
            panic!("expected next registration")
        };
        let Command::Register(pair) = *cmd else {
            panic!()
        };
        assert_eq!(pair.words()[0], 42);
        let next = tag.response(Response::Issued([1; 32], &()));
        let Instruction::Issue(Request::Prepare(local, 1)) = decode(&next) else {
            panic!("expected preparation at slot one")
        };
        let msg = RegisteredRequest {
            output: ClaimedOutput::new([23; 729]).unwrap(),
            proof: Fields::from_bytes(&[0; 5682]).unwrap(),
        };
        let second = Resume::<_, ()>::prepared(local, Some(msg));
        let Instruction::Issue(Request::Submit(sent, 1, words, out, _)) = decode(&second) else {
            panic!("expected byte submission at slot one")
        };
        assert_eq!((words[0], out[0]), (42, 23));
        let done = sent.response(Response::<()>::Decision(true));
        assert_eq!(done.accepted(), 2);
        assert!(done.complete());
        assert!(matches!(decode(&done), Instruction::Halt));
    }

    #[test]
    fn stop_before_next_slot_on_any_failure() {
        let mut input = vec![0; PAIR_BYTES * 2];
        input[PAIR_BYTES - 8..PAIR_BYTES].copy_from_slice(&u64::MAX.to_le_bytes());
        let bad = BatchState::begin(&input);
        assert!(matches!(decode(&bad), Instruction::Halt));
        assert!(!bad.complete());
        input[PAIR_BYTES - 8..PAIR_BYTES].fill(0);
        let at = BatchState::begin(&input).at;
        for state in [
            at.response(Response::<()>::Invalid),
            at.response(Response::<()>::Decision(false)),
            Resume::<_, ()>::prepared(at, None),
        ] {
            assert!(!state.complete());
            assert!(matches!(decode(&state), Instruction::Halt));
            assert_eq!(state.accepted(), 0);
        }
        let short = BatchState::begin(&input[..PAIR_BYTES - 1]);
        assert!(matches!(decode(&short), Instruction::Halt));
        assert!(BatchState::begin(&[]).complete());
    }
}
