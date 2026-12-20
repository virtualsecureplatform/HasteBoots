//! Fuel for an adaptive registered program. Each outgoing transition
//! consumes one tick. A halted state can be inspected again. A denied
//! contact consumes a tick and provides no continuation.
//!
//! Counts are per invocation. The driver never inspects a state beyond
//! the supplied horizon. Callbacks may do additional work, so these
//! counters alone cannot enforce time or memory limits on untrusted code.

/// One decoded instruction with its pending operation, if any.
pub enum Instruction<S, Q, C> {
    /// Preserve the current state and return.
    Halt,
    /// Advance without consulting the service.
    Local(S),
    /// Advance using a public key observation.
    PublicKey(Q),
    /// Ask for exactly one service operation.
    Issue(C),
}

/// A program chooses its next instruction using the current state.
pub trait Machine<Q, C>: Sized {
    /// Decode one instruction. A halt has no successor.
    fn decode(&self) -> Instruction<Self, Q, C>;
}

/// Interface for interpreting a program's pending operations.
pub trait Access<S, Q, C> {
    /// Provide the public key observation and resume the computation.
    fn public_key(&self, pending: Q) -> S;

    /// Execute one service operation. A denial closes the interaction.
    fn issue(&mut self, pending: C) -> Option<S>;
}

/// Logical instruction counts for a single horizon. The sum fits in
/// the original u128 fuel even when that fuel is u128::MAX.
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Ticks {
    /// Purely local transitions.
    pub steps: u128,
    /// Transitions that observe the public key.
    pub keys: u128,
    /// Service contacts, including a final denial.
    pub calls: u128,
}

impl Ticks {
    /// Combine two disjoint execution segments. Returns None if a
    /// counter would exceed u128. Neither argument is modified.
    pub fn checked_sum(&self, next: &Self) -> Option<Self> {
        let Some(steps) = self.steps.checked_add(next.steps) else {
            return None;
        };
        let Some(keys) = self.keys.checked_add(next.keys) else {
            return None;
        };
        let Some(calls) = self.calls.checked_add(next.calls) else {
            return None;
        };
        Some(Self { steps, keys, calls })
    }
}

/// Run a finite prefix. Each branch increments at most one counter, and
/// the counters start from zero. The result can be resumed with a new
/// horizon and the same device if a program state was returned.
pub fn run<Q, C, S: Machine<Q, C>, D: Access<S, Q, C>>(
    device: &mut D,
    mut state: S,
    mut fuel: u128,
) -> (Option<S>, Ticks) {
    let mut used = Ticks {
        steps: 0,
        keys: 0,
        calls: 0,
    };
    while fuel != 0 {
        fuel -= 1;
        match state.decode() {
            Instruction::Halt => break,
            Instruction::Local(next) => {
                used.steps += 1;
                state = next;
            }
            Instruction::PublicKey(pending) => {
                used.keys += 1;
                state = device.public_key(pending);
            }
            Instruction::Issue(pending) => {
                used.calls += 1;
                let Some(next) = device.issue(pending) else {
                    return (None, used);
                };
                state = next;
            }
        }
    }
    (Some(state), used)
}

/// A service operation and the continuation for its reply. The caller
/// supplies storage for all oracle and submission bytes. An output
/// buffer's length is the requested prefix length.
pub enum Request<T> {
    /// Read the shared raw oracle into a caller-sized buffer.
    Read(T, Vec<u8>, Vec<u8>),
    /// Register a pair or submit an existing typed request.
    Execute(
        T,
        usize,
        Box<super::Command<super::retained::Pair, super::retained::RegisteredSubmission>>,
    ),
    /// Submit input words, output words and the entire encoded proof.
    Submit(T, usize, Box<super::Inputs>, Box<[u64; 729]>, Vec<u8>),
    /// Ask the trusted local prover to prepare this slot.
    Prepare(T, usize),
}

/// Resume a program from one public reply. No private stream, verifier
/// entry or mutable service handle is supplied to a continuation.
pub trait Resume<S, D> {
    /// Resume from a paid oracle read.
    fn read(self, output: Vec<u8>) -> S;
    /// Resume from a registration or verification reply.
    fn response(self, reply: super::control::Response<'_, D>) -> S;
    /// Resume after a local attempt, including an unsuccessful one.
    fn prepared(self, proof: Option<super::retained::RegisteredRequest<super::body::Fields>>) -> S;
}

pub(crate) trait Endpoint<D> {
    fn read(&mut self, input: &[u8], output: &mut [u8]) -> Option<()>;
    fn execute(
        &mut self,
        index: usize,
        command: super::Command<super::retained::Pair, super::retained::RegisteredSubmission>,
    ) -> Option<super::control::Response<'_, D>>;
    fn submit(
        &mut self,
        index: usize,
        request: super::Submitted<'_>,
    ) -> Option<super::control::Response<'_, D>>;
    fn prepare(
        &mut self,
        index: usize,
    ) -> Option<super::retained::RegisteredRequest<super::body::Fields>>;
}

pub(crate) fn dispatch<S, D, T: Resume<S, D>, E: Endpoint<D>>(
    service: &mut E,
    request: Request<T>,
) -> Option<S> {
    match request {
        Request::Read(tag, input, mut output) => {
            let Some(()) = service.read(&input, &mut output) else {
                return None;
            };
            Some(tag.read(output))
        }
        Request::Execute(tag, index, command) => {
            let Some(reply) = service.execute(index, *command) else {
                return None;
            };
            Some(tag.response(reply))
        }
        Request::Submit(tag, index, inputs, output, fields) => {
            let offered = super::Submitted {
                inputs: &inputs,
                output: &output,
                fields: &fields,
            };
            let Some(reply) = service.submit(index, offered) else {
                return None;
            };
            Some(tag.response(reply))
        }
        Request::Prepare(tag, index) => Some(tag.prepared(service.prepare(index))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, PartialEq, Eq)]
    struct Phase(u32);

    impl Machine<u32, u32> for Phase {
        fn decode(&self) -> Instruction<Self, u32, u32> {
            match self.0 {
                0 => Instruction::Local(Phase(1)),
                1 => Instruction::PublicKey(2),
                7 | 8 => Instruction::Issue(self.0),
                9 => Instruction::Halt,
                _ => panic!("observed state outside the horizon"),
            }
        }
    }

    struct Device(Vec<u32>, bool);

    impl Access<Phase, u32, u32> for Device {
        fn public_key(&self, pending: u32) -> Phase {
            Phase(pending + 5)
        }
        fn issue(&mut self, pending: u32) -> Option<Phase> {
            self.0.push(pending);
            self.1.then_some(Phase(pending + 1))
        }
    }

    #[test]
    fn exact_horizons_and_resume() {
        let mut device = Device(Vec::new(), true);
        let used = |steps, keys, calls| Ticks { steps, keys, calls };
        assert_eq!(
            run(&mut device, Phase(99), 0),
            (Some(Phase(99)), used(0, 0, 0))
        );
        let (pending, first) = run(&mut device, Phase(0), 2);
        assert_eq!(first, used(1, 1, 0));
        assert!(device.0.is_empty());
        let (pending, second) = run(&mut device, pending.unwrap(), 1);
        assert_eq!(second, used(0, 0, 1));
        assert_eq!(device.0, [7]);
        assert_eq!(
            run(&mut device, pending.unwrap(), u128::MAX),
            (Some(Phase(9)), used(0, 0, 1))
        );
        assert_eq!(device.0, [7, 8]);
        let mut fresh = Device(Vec::new(), true);
        assert_eq!(
            run(&mut fresh, Phase(0), 4),
            (Some(Phase(9)), used(1, 1, 2))
        );
        assert_eq!(fresh.0, device.0);
    }

    #[test]
    fn denied_contact_is_final_and_charged() {
        let mut device = Device(Vec::new(), false);
        assert_eq!(
            run(&mut device, Phase(0), u128::MAX),
            (
                None,
                Ticks {
                    steps: 1,
                    keys: 1,
                    calls: 1
                }
            )
        );
        assert_eq!(device.0, [7]);
    }
}
