//! A single measured registry, program and prover source. A live session
//! exposes no mutable access to its inner service or pending continuation.
use super::{InstalledService, Packet, PublicKey, kernel};
use crate::v13::{CappedResources, Measurement, ResourceWeights, SessionCost, WeightedCost, clock};
use kernel::{device, ledger::Ledger};
use rand::CryptoRng;
use std::marker::PhantomData;

pub use kernel::ledger::RunStatus;

/// Initial program state and the advice bytes charged once for the session.
pub struct ProgramInput<'a, S> {
    advice: &'a [u8],
    initial: S,
}

impl<'a, S> ProgramInput<'a, S> {
    /// Load the initial state from the exact bytes used in the final quote.
    /// Include any computation by `load` in the caller's external work.
    pub fn load(advice: &'a [u8], load: impl FnOnce(&'a [u8]) -> S) -> Self {
        Self {
            advice,
            initial: load(advice),
        }
    }
}

enum Streams<P> {
    Serial(P),
    Indexed(Vec<P>),
}

/// A retry-limited registered program with one cumulative measurement.
///
/// Use independent sources for registration salts and prover randomness.
/// The program and callbacks must obey the registered machine model. This
/// interface does not sandbox them or account for their internal work.
pub struct MeasuredSession<'a, R, P, S, Q, T> {
    service: InstalledService<R>,
    streams: Streams<P>,
    advice: &'a [u8],
    ledger: Option<Ledger<S>>,
    // Fix the instruction and callback types for all resumptions.
    program: PhantomData<fn() -> (Q, T)>,
}

impl PublicKey {
    /// Install a fresh registry with a single chronological prover stream.
    pub fn metered_serial<R, P, S, Q, T>(
        self,
        salts: R,
        count: usize,
        balance: u128,
        retries: u64,
        prover: P,
        program: ProgramInput<'_, S>,
    ) -> MeasuredSession<'_, R, P, S, Q, T>
    where
        R: CryptoRng,
        P: CryptoRng,
        S: clock::Machine<Q, clock::Request<T>>,
        Q: FnOnce(&PublicKey) -> S,
        T: clock::Resume<S, Packet>,
    {
        MeasuredSession::begin(
            self.registered_service_with_retries(salts, count, balance, retries),
            Streams::Serial(prover),
            program,
        )
    }

    /// Install one slot per independent prover stream, in vector order.
    pub fn metered_indexed<R, P, S, Q, T>(
        self,
        salts: R,
        balance: u128,
        retries: u64,
        provers: Vec<P>,
        program: ProgramInput<'_, S>,
    ) -> MeasuredSession<'_, R, P, S, Q, T>
    where
        R: CryptoRng,
        P: CryptoRng,
        S: clock::Machine<Q, clock::Request<T>>,
        Q: FnOnce(&PublicKey) -> S,
        T: clock::Resume<S, Packet>,
    {
        MeasuredSession::begin(
            self.registered_service_with_retries(salts, provers.len(), balance, retries),
            Streams::Indexed(provers),
            program,
        )
    }
}

impl<'a, R, P, S, Q, T> MeasuredSession<'a, R, P, S, Q, T>
where
    R: CryptoRng,
    P: CryptoRng,
    S: clock::Machine<Q, clock::Request<T>>,
    Q: FnOnce(&PublicKey) -> S,
    T: clock::Resume<S, Packet>,
{
    fn begin(
        service: InstalledService<R>,
        streams: Streams<P>,
        input: ProgramInput<'a, S>,
    ) -> Self {
        Self {
            service,
            streams,
            advice: input.advice,
            ledger: Some(Ledger::new(input.initial)),
            program: PhantomData,
        }
    }

    /// Run up to `fuel` more instructions. The lifetime horizon is bounded by
    /// u128::MAX. Terminal states and zero fuel have no effect. If a callback
    /// unwinds, no stale continuation or partial measurement can be reused.
    pub fn advance(&mut self, fuel: u128) -> RunStatus {
        let Some(log) = self.ledger.take() else {
            return RunStatus::Interrupted;
        };
        let store = &mut self.service;
        self.ledger = match &mut self.streams {
            Streams::Serial(rng) => {
                let port = device::Port::new(store, device::Serial(rng), crate::v13::RawShake);
                log.advance(port, fuel).0
            }
            Streams::Indexed(bank) => {
                let port = device::Port::new(
                    store,
                    device::Indexed(bank.as_mut_slice()),
                    crate::v13::RawShake,
                );
                log.advance(port, fuel).0
            }
        };
        self.status()
    }

    /// Current execution status without invoking the program.
    pub fn status(&self) -> RunStatus {
        self.ledger
            .as_ref()
            .map_or(RunStatus::Interrupted, Ledger::status)
    }

    /// Remaining admission credit, including any balance left on denial.
    pub fn remaining(&self) -> u128 {
        self.service.remaining()
    }

    /// Cumulative receipt for completed segments. Unavailable on interruption.
    pub fn measurement(&self) -> Option<&Measurement> {
        self.ledger.as_ref().map(|log| &log.receipt)
    }

    /// Service allowance at this prefix, including a single key setup.
    pub fn resources(&self) -> Option<CappedResources> {
        self.ledger.as_ref()?;
        self.service.capped_resources()
    }

    /// Program cost including remote admission credits. Pass the cumulative
    /// external work, including preprocessing and callback computation.
    pub fn program_cost(&self, additional: u128) -> Option<WeightedCost> {
        self.measurement()?.program_cost(self.advice, additional)
    }

    /// Price the cumulative controller and one service snapshot together.
    /// Replaces the program's admission credits with weighted service work.
    /// The external work is cumulative and includes all preprocessing.
    pub fn session_cost(&self, weights: &ResourceWeights, additional: u128) -> Option<SessionCost> {
        self.measurement()?
            .session_cost(&self.resources()?, weights, self.advice, additional)
    }

    /// End the session and recover the final or suspended machine state.
    /// Denial or interruption leaves no state to recover.
    pub fn into_state(self) -> Option<S> {
        self.ledger?.state
    }
}

pub use kernel::batch_client::BatchState;

type BatchMachine<'a, R, P> = MeasuredSession<
    'a,
    R,
    P,
    BatchState<'a>,
    fn(&PublicKey) -> BatchState<'a>,
    kernel::batch_client::Position<'a>,
>;

/// A measured sequence of registered pairs with no caller-supplied
/// instructions. Each slot gets one preparation attempt, in input order.
/// A halt is successful only if the final state reports `complete()`.
pub struct BatchSession<'a, R, P> {
    inner: BatchMachine<'a, R, P>,
}

impl PublicKey {
    /// Register, prepare and check each pair under one key, using a
    /// chronological private stream. Each pair consists of 1458 little-endian
    /// u64 words. A partial record prevents installation. A noncanonical word
    /// halts at its slot, preserving all earlier decisions and charges.
    pub fn batch_serial<'a, R: CryptoRng, P: CryptoRng>(
        self,
        salts: R,
        balance: u128,
        prover: P,
        pairs: &'a [u8],
    ) -> Option<BatchSession<'a, R, P>> {
        let count = kernel::batch_client::width(pairs)?;
        let program = ProgramInput::load(pairs, BatchState::begin);
        let inner = self.metered_serial(salts, count, balance, 0, prover, program);
        Some(BatchSession { inner })
    }

    /// As in `batch_serial`, with exactly one independent private stream
    /// per pair. Check the stream count before allocating the registry.
    pub fn batch_indexed<'a, R: CryptoRng, P: CryptoRng>(
        self,
        salts: R,
        balance: u128,
        provers: Vec<P>,
        pairs: &'a [u8],
    ) -> Option<BatchSession<'a, R, P>> {
        if kernel::batch_client::width(pairs)? != provers.len() {
            return None;
        }
        let program = ProgramInput::load(pairs, BatchState::begin);
        let inner = self.metered_indexed(salts, balance, 0, provers, program);
        Some(BatchSession { inner })
    }
}

impl<'a, R: CryptoRng, P: CryptoRng> BatchSession<'a, R, P> {
    /// Grant up to `fuel` additional instructions. A successful pair takes
    /// three calls. A final halt check takes one more decode.
    pub fn advance(&mut self, fuel: u128) -> RunStatus {
        self.inner.advance(fuel)
    }

    /// Suspension, termination, denial, exhaustion or interruption.
    pub fn status(&self) -> RunStatus {
        self.inner.status()
    }

    /// Read the current prefix and any pending result. Denial and
    /// interruption erase the continuation.
    pub fn state(&self) -> Option<&BatchState<'a>> {
        self.inner.ledger.as_ref()?.state.as_ref()
    }

    /// Remote credits available to the rest of the batch.
    pub fn remaining(&self) -> u128 {
        self.inner.remaining()
    }

    /// One cumulative receipt across all resumptions.
    pub fn measurement(&self) -> Option<&Measurement> {
        self.inner.measurement()
    }

    /// Service reserve for the current prefix, including setup.
    pub fn resources(&self) -> Option<CappedResources> {
        self.inner.resources()
    }

    /// Additional controller work reserved for pair decoding and proof
    /// handling. This amount is already included in both cost reports.
    pub fn controller_reserve(&self) -> Option<WeightedCost> {
        kernel::batch_price::reserve(self.measurement()?)
    }

    /// Advice, decoded instructions, payloads, controller reserve and the
    /// credits spent on remote requests. Excludes external preparation of
    /// the input pairs and any work by observers of the service.
    pub fn program_cost(&self) -> Option<WeightedCost> {
        kernel::batch_price::program(self.measurement()?, self.inner.advice)
    }

    /// Price the same client with a weighted service reserve, including
    /// key setup once. The controller includes one full record scan and
    /// validation allowance per decode, plus three passes over received bytes.
    pub fn session_cost(&self, weights: &ResourceWeights) -> Option<SessionCost> {
        kernel::batch_price::session(
            self.measurement()?,
            &self.resources()?,
            weights,
            self.inner.advice,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v13::{Response, body::Fields, native::RegisteredRequest};
    use clock::{Instruction, Request};
    use rand::{SeedableRng, rngs::StdRng};

    #[derive(Clone, Copy)]
    enum Step {
        Start,
        Read,
        Crash,
        Done,
    }

    type Key = fn(&PublicKey) -> Step;
    impl clock::Machine<Key, Request<Self>> for Step {
        fn decode(&self) -> Instruction<Self, Key, Request<Self>> {
            match self {
                Self::Start => Instruction::Local(Self::Read),
                Self::Read | Self::Crash => {
                    Instruction::Issue(Request::Read(*self, vec![1, 2, 3], vec![0; 5]))
                }
                Self::Done => Instruction::Halt,
            }
        }
    }

    impl clock::Resume<Self, Packet> for Step {
        fn read(self, output: Vec<u8>) -> Self {
            assert_eq!(output.len(), 5);
            if matches!(self, Self::Crash) {
                panic!("interrupted after debit");
            }
            Self::Done
        }
        fn response(self, _: Response<'_, Packet>) -> Self {
            unreachable!()
        }
        fn prepared(self, _: Option<RegisteredRequest<Fields>>) -> Self {
            unreachable!()
        }
    }

    fn key() -> PublicKey {
        use super::super::{D, empty};
        PublicKey::new(vec![empty(); D * 16], vec![empty(); 13]).unwrap()
    }

    #[test]
    #[ignore = "builds and commits the full evaluation key"]
    fn advice_resume_and_terminal_status() {
        let input = ProgramInput::load(b"one", |bytes| {
            assert_eq!(bytes, b"one");
            Step::Start
        });
        let mut session = key().metered_serial(
            StdRng::from_seed([13; 32]),
            2,
            4,
            0,
            StdRng::from_seed([23; 32]),
            input,
        );
        use RunStatus::*;
        assert!(matches!(session.advance(0), Running));
        assert_eq!(session.program_cost(7).unwrap().low, 10);
        assert!(matches!(session.advance(1), Running));
        assert!(matches!(session.advance(1), Running));
        assert_eq!(session.measurement().unwrap().decoded(), 2);
        assert!(matches!(session.advance(u128::MAX), Halted));
        assert!(matches!(session.advance(7), Halted));
        assert_eq!(session.measurement().unwrap().decoded(), 3);
        assert_eq!(session.remaining(), 2);
        assert_eq!(session.program_cost(7).unwrap().low, 23);
        let prices = ResourceWeights {
            slot: 11,
            ..Default::default()
        };
        let billed = session.session_cost(&prices, 7).unwrap();
        assert_eq!(billed.controller.low, 21);
        assert_eq!(billed.service.low, 22);
        assert_eq!((billed.total.high, billed.total.low), (0, 43));
        assert!(matches!(session.into_state(), Some(Step::Done)));
    }

    #[test]
    #[ignore = "builds and commits the full evaluation key"]
    fn indexed_denial_is_terminal() {
        let mut session = key().metered_indexed(
            StdRng::from_seed([31; 32]),
            1,
            4,
            vec![StdRng::from_seed([29; 32]), StdRng::from_seed([47; 32])],
            ProgramInput::load(b"", |_| Step::Read),
        );
        assert_eq!(session.resources().unwrap().slots, 2);
        assert!(matches!(session.advance(1), RunStatus::Denied));
        assert!(matches!(session.advance(3), RunStatus::Denied));
        let bill = session.measurement().unwrap();
        assert_eq!(
            (bill.decoded(), bill.ticks().calls, bill.prepaid()),
            (1, 1, 0)
        );
        assert_eq!(session.remaining(), 1);
        assert_eq!(session.program_cost(0).unwrap().low, 4);
        assert!(session.into_state().is_none());
    }

    #[test]
    #[cfg(panic = "unwind")]
    #[ignore = "builds and commits the full evaluation key"]
    fn interrupted_call_cannot_reuse_a_receipt() {
        let mut session = key().metered_serial(
            StdRng::from_seed([1; 32]),
            1,
            5,
            0,
            StdRng::from_seed([2; 32]),
            ProgramInput::load(b"abc", |_| Step::Crash),
        );
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| session.advance(1)));
        assert!(caught.is_err());
        assert_eq!(session.remaining(), 3);
        assert!(matches!(session.advance(10), RunStatus::Interrupted));
        assert!(session.measurement().is_none());
        assert!(session.resources().is_none());
        assert!(session.program_cost(0).is_none());
        assert!(
            session
                .session_cost(&ResourceWeights::default(), 0)
                .is_none()
        );
        assert!(session.into_state().is_none());
    }

    #[test]
    #[ignore = "checks a complete registered pair and an invalid successor"]
    fn standard_batch_prices_and_resumes() {
        const FEE: u128 = 110_580_000_000_001;
        let mut input = vec![0; 2 * 1458 * 8];
        input[1458 * 8..1459 * 8].copy_from_slice(&u64::MAX.to_le_bytes());
        let mut session = key()
            .batch_serial(
                StdRng::seed_from_u64(5),
                2 + FEE,
                StdRng::seed_from_u64(6),
                &input,
            )
            .unwrap();
        assert!(matches!(session.advance(0), RunStatus::Running));
        assert!(matches!(session.advance(2), RunStatus::Running));
        assert!(session.state().unwrap().pending().is_some());
        assert_eq!(session.remaining(), FEE);
        assert!(matches!(session.advance(1), RunStatus::Running));
        assert_eq!(session.state().unwrap().accepted(), 1);
        assert_eq!(session.remaining(), 0);
        assert!(matches!(session.advance(1), RunStatus::Halted));
        assert!(!session.state().unwrap().complete());
        assert!(matches!(session.advance(10), RunStatus::Halted));
        let receipt = session.measurement().unwrap();
        assert_eq!((receipt.decoded(), receipt.ticks().calls), (4, 3));
        assert_eq!(receipt.prepaid(), 2 + FEE);
        assert_eq!(session.resources().unwrap().slots, 2);
        let bytes = receipt.payload().as_ref().unwrap();
        let fixed = 4 * 13122 + 3 * bytes.received.low;
        let controller = input.len() as u128 + 4 + bytes.sent.low + bytes.received.low + fixed;
        let bill = session
            .session_cost(&ResourceWeights {
                slot: 37,
                ..Default::default()
            })
            .unwrap();
        assert_eq!(session.controller_reserve().unwrap().low, fixed);
        assert_eq!((bill.controller.high, bill.controller.low), (0, controller));
        assert_eq!((bill.total.high, bill.total.low), (0, controller + 74));
        assert_eq!(session.program_cost().unwrap().low, controller + 2 + FEE);
    }

    #[test]
    #[ignore = "checks a complete indexed registration"]
    fn standard_indexed_batch_checks_all_words() {
        let input = vec![0; 1458 * 8];
        let mut session = key()
            .batch_indexed(
                StdRng::seed_from_u64(7),
                110_580_000_000_003,
                vec![StdRng::seed_from_u64(8)],
                &input,
            )
            .unwrap();
        assert!(matches!(session.advance(u128::MAX), RunStatus::Halted));
        let end = session.state().unwrap();
        assert!(end.complete());
        assert_eq!(end.accepted(), 1);
        assert!(end.pending().is_none());
        assert_eq!(session.measurement().unwrap().decoded(), 4);
    }
}
