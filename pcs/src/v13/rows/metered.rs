//! A single measured registry, program and prover source. A live session
//! exposes no mutable access to its inner service or pending continuation.
use super::{InstalledService, Packet, PublicKey, kernel};
use crate::v13::{CappedResources, Measurement, ResourceWeights, SessionCost, WeightedCost, clock};
use kernel::{
    execution::Accounted,
    journal::Journal,
    runner::{Session, Streams},
};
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

/// A retry-limited registered program with one cumulative measurement.
///
/// Use independent sources for registration salts and prover randomness.
/// The program and callbacks must obey the registered machine model. This
/// interface does not sandbox them or account for their internal work.
pub struct MeasuredSession<'a, R, P, S, Q, T> {
    tracked: Accounted<Machine<'a, R, P, S>>,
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
            Journal::new(program.advice, program.initial),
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
            Journal::new(program.advice, program.initial),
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
    fn begin(service: InstalledService<R>, streams: Streams<P>, journal: Journal<'a, S>) -> Self {
        Self {
            tracked: Accounted::begin(Session::begin(journal, service, streams)),
            program: PhantomData,
        }
    }

    /// Run up to `fuel` more instructions. The lifetime horizon is bounded by
    /// u128::MAX. Zero fuel and terminal calls only count toward the host
    /// grant total. If a callback unwinds, the owner and receipt are lost.
    pub fn advance(&mut self, fuel: u128) -> RunStatus {
        self.tracked.advance::<_, Q, T>(crate::v13::RawShake, fuel)
    }

    /// Current execution status without invoking the program.
    pub fn status(&self) -> RunStatus {
        self.tracked.inner.status()
    }

    /// Remaining admission credit, including any balance left on denial.
    /// An interrupted session has no usable credit.
    pub fn remaining(&self) -> u128 {
        self.tracked.inner.remaining()
    }

    /// Cumulative receipt for completed segments. Unavailable on interruption.
    pub fn measurement(&self) -> Option<&Measurement> {
        self.tracked.inner.measurement()
    }

    /// Service allowance at this prefix, including a single key setup.
    pub fn resources(&self) -> Option<CappedResources> {
        self.tracked.inner.resources()
    }

    /// Program cost including remote admission credits. Pass the cumulative
    /// external work, including preprocessing and callback computation.
    pub fn program_cost(&self, additional: u128) -> Option<WeightedCost> {
        self.tracked.inner.program_cost(additional)
    }

    /// Price the cumulative controller and one service snapshot together.
    /// Replaces the program's admission credits with weighted service work.
    /// The external work is cumulative and includes all preprocessing.
    pub fn session_cost(&self, weights: &ResourceWeights, additional: u128) -> Option<SessionCost> {
        self.tracked.inner.session_cost(weights, additional)
    }

    /// Quote both alternative totals, charging every entry to `advance`
    /// even at zero fuel or after termination. Use `external` once for
    /// preprocessing, callback execution and any other unmeasured work.
    /// Returns None if measurement is unavailable or if the number of
    /// grants has exceeded u128::MAX.
    pub fn execution_cost(
        &self,
        weights: &ResourceWeights,
        per_grant: u32,
        external: u128,
    ) -> Option<crate::v13::ExecutionCost> {
        self.tracked.program_quote(weights, per_grant, external)
    }

    /// End the session and recover the final or suspended machine state.
    /// Denial or interruption leaves no state to recover.
    pub fn into_state(self) -> Option<S> {
        self.tracked.inner.into_state()
    }
}

pub use kernel::batch_client::BatchState;

type Machine<'a, R, P, S> =
    Session<'a, PublicKey, crate::v13::gate::RegisteredVerifier, R, Packet, P, S>;

/// A measured sequence of registered pairs with no caller-supplied
/// instructions. Each slot gets one preparation attempt, in input order.
/// A halt is successful only if the final state reports `complete()`.
pub struct BatchSession<'a, R, P> {
    tracked: Accounted<Machine<'a, R, P, BatchState<'a>>>,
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
        self.start_batch(salts, balance, Streams::Serial(prover), pairs)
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
        self.start_batch(salts, balance, Streams::Indexed(provers), pairs)
    }

    fn start_batch<'a, R: CryptoRng, P: CryptoRng>(
        self,
        salts: R,
        balance: u128,
        streams: Streams<P>,
        pairs: &'a [u8],
    ) -> Option<BatchSession<'a, R, P>> {
        let (count, journal) = streams.journal(pairs)?;
        let owner = self.registered_service_with_retries(salts, count, balance, 0);
        let inner = Session::begin(journal, owner, streams);
        Some(BatchSession {
            tracked: Accounted::begin(inner),
        })
    }
}

impl<'a, R: CryptoRng, P: CryptoRng> BatchSession<'a, R, P> {
    /// Grant up to `fuel` additional instructions. A successful pair takes
    /// three calls. A final halt check takes one more decode.
    pub fn advance(&mut self, fuel: u128) -> RunStatus {
        self.tracked
            .advance::<_, fn(&PublicKey) -> BatchState<'a>, kernel::batch_client::Position<'a>>(
                crate::v13::RawShake,
                fuel,
            )
    }

    /// Suspension, termination, denial, exhaustion or interruption.
    pub fn status(&self) -> RunStatus {
        self.tracked.inner.status()
    }

    /// Read the current prefix and any pending result. Denial and
    /// interruption erase the continuation.
    pub fn state(&self) -> Option<&BatchState<'a>> {
        self.tracked.inner.state()
    }

    /// Remote credits available to the rest of the batch. An unwinding
    /// callback discards the owner, leaving zero usable credits.
    pub fn remaining(&self) -> u128 {
        self.tracked.inner.remaining()
    }

    /// One cumulative receipt across all resumptions.
    pub fn measurement(&self) -> Option<&Measurement> {
        self.tracked.inner.measurement()
    }

    /// Service reserve for the current prefix, including setup.
    pub fn resources(&self) -> Option<CappedResources> {
        self.tracked.inner.resources()
    }

    /// Additional controller work reserved for pair decoding and proof
    /// handling. This amount is already included in both cost reports.
    pub fn controller_reserve(&self) -> Option<WeightedCost> {
        self.tracked.inner.reserve()
    }

    /// Advice, decoded instructions, payloads, controller reserve and the
    /// credits spent on remote requests. Excludes external preparation of
    /// the input pairs and any work by observers of the service.
    pub fn program_cost(&self) -> Option<WeightedCost> {
        self.tracked.inner.program()
    }

    /// Price the same client with a weighted service reserve, including
    /// key setup once. The controller includes one full record scan and
    /// validation allowance per decode, plus three passes over received bytes.
    pub fn session_cost(&self, weights: &ResourceWeights) -> Option<SessionCost> {
        self.tracked.inner.session(weights)
    }

    /// Price the entire execution at this prefix, including the cost of
    /// entering the client on every call to `advance`, even at zero fuel
    /// or after termination. Include preprocessing, input acquisition and
    /// unmetered observer work once in `external`. The program and session
    /// prices both include this overhead. They are alternative totals.
    ///
    /// Returns None on interruption or after more than u128::MAX calls.
    /// The protocol-only measurement and prices keep their own units.
    pub fn execution_cost(
        &self,
        weights: &ResourceWeights,
        per_grant: u32,
        external: u128,
    ) -> Option<crate::v13::ExecutionCost> {
        self.tracked.quote(weights, per_grant, external)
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
        let quote = session.execution_cost(&prices, 5, 7).unwrap();
        assert_eq!(quote.grants, 5);
        assert_eq!((quote.overhead.high, quote.overhead.low), (0, 32));
        assert_eq!(quote.program.low, 23 + 25);
        assert_eq!(quote.session.controller.low, 21 + 25);
        assert_eq!(quote.session.service.low, 22);
        assert_eq!(
            (quote.session.total.high, quote.session.total.low),
            (0, 43 + 25)
        );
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
        let weights = ResourceWeights::default();
        let first = session.execution_cost(&weights, 3, u128::MAX).unwrap();
        assert_eq!(first.grants, 2);
        assert_eq!((first.program.high, first.program.low), (1, 9));
        assert!(matches!(session.advance(0), RunStatus::Denied));
        let again = session.execution_cost(&weights, 3, u128::MAX).unwrap();
        assert_eq!(again.grants, 3);
        assert_eq!((again.program.high, again.program.low), (1, 12));
        assert_eq!((again.session.total.high, again.session.total.low), (1, 12));
        assert_eq!(session.remaining(), 1);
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
        assert!(matches!(session.status(), RunStatus::Interrupted));
        assert_eq!(session.remaining(), 0);
        assert!(
            session
                .execution_cost(&ResourceWeights::default(), 1, 2)
                .is_none()
        );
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
