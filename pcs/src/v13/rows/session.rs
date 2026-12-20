//! One trusted installation per registered slot. Only registration, public
//! oracle reads and submissions belong to the remote interface.
use super::kernel::Submitted;
use super::{Native, Packet, Pair, PublicKey, Registered, kernel};
use crate::v13::gate::RegisteredVerifier;
use crate::v13::native::{RegisteredRequest, RegisteredSubmission};
use crate::v13::{Command, Domain, Response, Service, body, clock};
use rand::CryptoRng;

type Request = RegisteredRequest<body::Fields>;

/// Opaque verifier state. The installation path borrows the very same
/// key, pair, salt and packet that registration placed in the service.
pub struct PreparedVerifiers {
    store: kernel::control::Prepared<Box<RegisteredVerifier>>,
}

/// A reusable key and a single prepaid registry for all submissions.
pub type InstalledService<R> = Service<Registered<Native<PreparedVerifiers>>, R, Pair, Packet>;

impl PublicKey {
    /// Commit this key once. Use a private salt RNG independent of the
    /// prover. Allocate one empty verifier entry per registration slot.
    pub fn registered_service<R: CryptoRng>(
        self,
        rng: R,
        count: usize,
        balance: u128,
    ) -> InstalledService<R> {
        self.start_service(rng, count, balance, None)
    }

    /// Reserve one local proof attempt per fresh registration and share
    /// `retries` additional attempts across the registry. The cap applies
    /// across both proving methods. Use zero for a single try per slot.
    /// Failed attempts spend their ticket. The remote credit is unchanged.
    pub fn registered_service_with_retries<R: CryptoRng>(
        self,
        rng: R,
        count: usize,
        balance: u128,
        retries: u64,
    ) -> InstalledService<R> {
        self.start_service(rng, count, balance, Some(retries))
    }

    fn start_service<R: CryptoRng>(
        self,
        rng: R,
        count: usize,
        balance: u128,
        retries: Option<u64>,
    ) -> InstalledService<R> {
        let setup = kernel::tree_fold::start(
            &super::Workers,
            &self.blind,
            &self.switch,
            rng,
            count,
            balance,
            retries,
        )
        .expect("fixed v13 key schedule");
        let tables = Native {
            key: self,
            verifier: PreparedVerifiers {
                store: setup.prepared,
            },
        };
        Service {
            backend: Registered::from_bound(tables, setup.bound),
            client: setup.client,
        }
    }
}

impl kernel::retained::Registry<Pair, Packet> for Registered<Native<PreparedVerifiers>> {
    type Job = RegisteredVerifier;

    fn packet_for(&self, domain: Domain, inputs: &Pair) -> Packet {
        let key = &self.tables().key;
        kernel::tree_fold::packet(
            &super::Workers,
            domain,
            self.bound(),
            &*key.table,
            &key.blind,
            &key.switch,
            inputs,
        )
        .expect("fixed v13 registration schedule")
    }

    fn pair_words(pair: &Pair) -> &kernel::Inputs {
        pair.words()
    }

    fn entries(&self) -> &[Option<Box<RegisteredVerifier>>] {
        self.tables().verifier.store.entries()
    }
}

impl<R: CryptoRng> InstalledService<R> {
    /// Bound one key, all paid remote operations and one successful local
    /// preparation per installed slot. Failed prover attempts are outside
    /// this model. The estimate never inspects private verifier state.
    pub fn work_bound(&self) -> crate::v13::WorkBound {
        self.work().bound()
    }

    /// Bound private sampler traffic for one local attempt per fresh
    /// registration plus a caller-specified allowance for extra attempts
    /// across all slots. This is an estimate. It does not enforce a retry
    /// policy or reveal the number of private draws or failures.
    pub fn private_work_bound(&self, retry_cap: u64) -> crate::v13::PrivateWork {
        self.work().private_bound(retry_cap)
    }

    /// Bound PBS and row encoding work for key setup, registrations and
    /// one local preparation per fresh slot plus any allowed retries.
    /// Use the same registry-wide retry cap as for `private_work_bound`.
    /// Neither report observes private progress or enforces the cap.
    pub fn transform_work_bound(&self, retry_cap: u64) -> crate::v13::TransformWork {
        self.work().transform_bound(retry_cap)
    }

    /// Private sampling and transform bounds under the configured retry
    /// limit, including failed attempts. Return None in uncapped mode.
    /// Only the original limit and public counters enter these bounds.
    pub fn capped_work(&self) -> Option<(crate::v13::PrivateWork, crate::v13::TransformWork)> {
        self.backend
            .tables()
            .verifier
            .store
            .capped_work(&self.client)
    }

    /// Nonce-search allowance under the registry-wide retry limit.
    /// Covers partial and exhausted searches, including failed preparations.
    /// Returns None when the registry has no enforced retry limit.
    pub fn capped_mining_work(&self) -> Option<crate::v13::MiningWork> {
        self.backend
            .tables()
            .verifier
            .store
            .capped_mining_work(&self.client)
    }

    /// Bound all local proof oracle traffic, including failed attempts.
    /// This includes `capped_mining_work`. Returns None without an enforced cap.
    pub fn capped_oracle_work(&self) -> Option<crate::v13::OracleWork> {
        self.backend
            .tables()
            .verifier
            .store
            .capped_oracle_work(&self.client)
    }

    /// Bound the whole session through the current public counters. Charge
    /// one key, all remote work and the full local attempt allowance, even
    /// when every attempt fails. Count at most one published proof per
    /// installed slot. This includes `capped_oracle_work` and returns None
    /// without an enforced retry cap.
    pub fn capped_work_bound(&self) -> Option<crate::v13::WorkBound> {
        self.backend
            .tables()
            .verifier
            .store
            .capped_work_bound(&self.client)
    }

    /// Collect the public work bounds at one counter snapshot. This uses
    /// the original retry cap even after attempts have consumed tickets.
    /// Returns None for an uncapped service.
    pub fn capped_resources(&self) -> Option<crate::v13::CappedResources> {
        self.backend
            .tables()
            .verifier
            .store
            .capped_resources(&self.client)
    }

    /// Register an input pair using the same registry and balance as
    /// both submission methods.
    pub fn register_pair(&mut self, index: usize, inputs: Pair) -> Option<Response<'_, Packet>> {
        self.execute::<RegisteredSubmission>(index, Command::Register(inputs))
    }

    /// Prepay one submission, then compare the two inputs and output
    /// word for word and decode the registered Fields wire format.
    /// A malformed or oversized proof on an occupied slot is a paid
    /// negative decision. Missing slots are paid invalid operations.
    pub fn submit_bytes(
        &mut self,
        index: usize,
        inputs: &[u64; 1458],
        output: &[u64; 729],
        fields: &[u8],
    ) -> Option<Response<'_, Packet>> {
        self.client.submit(
            &self.backend,
            index,
            Submitted {
                inputs,
                output,
                fields,
            },
        )
    }

    /// Trusted local proving operation outside the prepaid remote interface.
    /// Build and install once, returning only the public request. No proof,
    /// table, decoder, packet or salt is imported from a submitting peer.
    /// A failure keeps the slot empty. Retrying requires any configured
    /// retry budget to have a ticket remaining.
    pub fn prove_registered<P: CryptoRng>(&mut self, index: usize, rng: &mut P) -> Option<Request> {
        let mut registry = self;
        kernel::device::Source::prepare(kernel::device::Serial(rng), &mut registry, index).0
    }

    /// Prepare with one private RNG per slot. Supply fresh, independently
    /// seeded streams for this registry, separate from registration salts.
    /// Keep each stream in its original position across calls and retries.
    /// Missing streams return None without changing any stream or verifier.
    /// A started attempt may consume words even if it returns None.
    pub fn prove_indexed<P: CryptoRng>(
        &mut self,
        index: usize,
        streams: &mut [P],
    ) -> Option<Request> {
        let mut registry = self;
        kernel::device::Source::prepare(kernel::device::Indexed(streams), &mut registry, index).0
    }
}

impl<R: CryptoRng> kernel::device::Storage for &mut InstalledService<R> {
    type Packet = Packet;
    type Salt = R;
    type Key = PublicKey;
    type Backend = Registered<Native<PreparedVerifiers>>;

    fn key(&self) -> &PublicKey {
        &self.backend.tables().key
    }

    fn remote(
        &mut self,
    ) -> (
        &mut kernel::control::Client<R, Pair, Packet>,
        &Self::Backend,
    ) {
        (&mut self.client, &self.backend)
    }

    fn local(
        &mut self,
    ) -> (
        &kernel::control::Client<R, Pair, Packet>,
        &PublicKey,
        &mut kernel::control::Prepared<Box<RegisteredVerifier>>,
    ) {
        let tables = self.backend.tables_mut();
        (&self.client, &tables.key, &mut tables.verifier.store)
    }
}

impl<S, Q: FnOnce(&PublicKey) -> S> kernel::device::Inspect<PublicKey, S> for Q {
    fn inspect(self, key: &PublicKey) -> S {
        self(key)
    }
}

impl<R: CryptoRng> InstalledService<R> {
    /// Calculate the logical classical charge for a clock-driven
    /// interaction from a fresh registry. Supply the combined ticks of
    /// all its segments, the initial advice, and any separately counted
    /// work such as preprocessing or computation inside callbacks.
    ///
    /// This adds admitted credits, raw oracle traffic and offered proof
    /// bytes to the program charge. Calls are counted once, including
    /// local preparations and a final denial. Counts supplied by the
    /// caller are unauthenticated. This report does not debit credit.
    pub fn program_cost(
        &self,
        used: &clock::Ticks,
        advice: &[u8],
        additional: u128,
    ) -> crate::v13::WeightedCost {
        kernel::resources::program_cost(self.client.work(), used, advice, additional)
    }

    /// Run a trusted adaptive driver on this registry using one persistent
    /// private stream. The tick allowance applies to this call. Pass the
    /// returned state and the same stream to resume after fuel exhaustion.
    /// A denied contact returns no state and ends the interaction.
    pub fn run_serial<P, S, Q, T>(
        &mut self,
        rng: &mut P,
        state: S,
        fuel: u128,
    ) -> (Option<S>, clock::Ticks)
    where
        P: CryptoRng,
        S: clock::Machine<Q, clock::Request<T>>,
        Q: FnOnce(&PublicKey) -> S,
        T: clock::Resume<S, Packet>,
    {
        let mut port =
            kernel::device::Port::new(self, kernel::device::Serial(rng), crate::v13::RawShake);
        clock::run(&mut port, state, fuel)
    }

    /// Run the same instruction driver with a private stream per slot.
    /// Keep each stream at its original index on resumption. Local attempts
    /// and remote contacts use the existing registry limits across runs.
    pub fn run_indexed<P, S, Q, T>(
        &mut self,
        streams: &mut [P],
        state: S,
        fuel: u128,
    ) -> (Option<S>, clock::Ticks)
    where
        P: CryptoRng,
        S: clock::Machine<Q, clock::Request<T>>,
        Q: FnOnce(&PublicKey) -> S,
        T: clock::Resume<S, Packet>,
    {
        let mut port =
            kernel::device::Port::new(self, kernel::device::Indexed(streams), crate::v13::RawShake);
        clock::run(&mut port, state, fuel)
    }

    /// Run the serial clock and measure payloads on this segment. Counts
    /// include typed proof shapes and denied requests. A local proof
    /// receipt includes its output and proof. The payload is None for
    /// a structural encoding larger than usize. Counters, replies and
    /// stream updates are identical to `run_serial`.
    pub fn measure_serial<P, S, Q, T>(
        &mut self,
        rng: &mut P,
        state: S,
        fuel: u128,
    ) -> (Option<S>, crate::v13::Measurement)
    where
        P: CryptoRng,
        S: clock::Machine<Q, clock::Request<T>>,
        Q: FnOnce(&PublicKey) -> S,
        T: clock::Resume<S, Packet>,
    {
        let port =
            kernel::device::Port::new(self, kernel::device::Serial(rng), crate::v13::RawShake);
        kernel::traffic::measure(port, state, fuel).0
    }

    /// Run the per-slot clock and measure payloads on this segment. Counts
    /// include typed proof shapes and denied requests. A local proof
    /// receipt includes its output and proof. The payload is None for
    /// a structural encoding larger than usize. Counters, replies and
    /// stream updates are identical to `run_indexed`.
    pub fn measure_indexed<P, S, Q, T>(
        &mut self,
        streams: &mut [P],
        state: S,
        fuel: u128,
    ) -> (Option<S>, crate::v13::Measurement)
    where
        P: CryptoRng,
        S: clock::Machine<Q, clock::Request<T>>,
        Q: FnOnce(&PublicKey) -> S,
        T: clock::Resume<S, Packet>,
    {
        let port =
            kernel::device::Port::new(self, kernel::device::Indexed(streams), crate::v13::RawShake);
        kernel::traffic::measure(port, state, fuel).0
    }
}

#[cfg(test)]
mod tests {
    use super::kernel::retry::{self, RetryLimit};
    use super::*;
    use crate::v13::Salt;
    use rand::{RngCore, SeedableRng, rngs::StdRng};

    #[test]
    #[ignore = "one full registered proof in each clocked execution mode, run in release mode"]
    fn clocked_registration() {
        run_registration(false);
    }

    #[test]
    #[ignore = "checks transfer counts on a full serial and indexed proof"]
    fn measured_registration() {
        run_registration(true);
    }

    fn run_registration(measured: bool) {
        use super::super::{D, empty};
        use clock::{Instruction, Request as Call};
        use sha3::digest::{ExtendableOutput, Update, XofReader};
        use std::rc::Rc;

        const SUBMIT: u128 = 110_580_000_000_001;

        // Each step is enabled only by the expected reply to its predecessor.
        #[derive(Clone)]
        enum State {
            Start,
            Key,
            Read,
            Register,
            Prepare,
            Bytes(Rc<Request>),
            Typed(Rc<Request>),
            Truncated,
            Retry,
            Denied,
        }
        use State::*;

        type Lookup = fn(&PublicKey) -> State;
        impl clock::Machine<Lookup, Call<State>> for State {
            fn decode(&self) -> Instruction<Self, Lookup, Call<State>> {
                use Instruction::*;
                let pair = || Pair::new([0; 1458]).unwrap();
                Issue(match self {
                    Start => return Local(Key),
                    Key => return PublicKey(|_| Read),
                    Read | Denied => Call::Read(self.clone(), vec![1, 2, 3], vec![0xff; 140]),
                    Register => Call::Execute(Register, 0, Box::new(Command::Register(pair()))),
                    Prepare | Retry => Call::Prepare(self.clone(), 0),
                    Bytes(q) => Call::Submit(
                        self.clone(),
                        0,
                        Box::new([0; 1458]),
                        Box::new(*q.output.words()),
                        q.proof.to_bytes().unwrap(),
                    ),
                    Typed(q) => {
                        let proof = RegisteredSubmission::from_fields(
                            [0; 1458],
                            *q.output.words(),
                            &q.proof.to_bytes().unwrap(),
                        )
                        .unwrap();
                        Call::Execute(self.clone(), 0, Box::new(Command::Submit(proof)))
                    }
                    Truncated => Call::Submit(
                        Truncated,
                        0,
                        Box::new([0; 1458]),
                        Box::new([0; 729]),
                        vec![],
                    ),
                })
            }
        }

        impl clock::Resume<State, Packet> for State {
            fn read(self, output: Vec<u8>) -> Self {
                assert!(matches!(self, Read));
                let mut hash = sha3::Shake256::default();
                hash.update(&[1, 2, 3]);
                let mut expected = [0; 140];
                hash.finalize_xof().read(&mut expected);
                assert_eq!(output, expected);
                Register
            }
            fn response(self, reply: Response<'_, Packet>) -> Self {
                match (self, reply) {
                    (Register, Response::Issued(_, _)) => Prepare,
                    (Bytes(q), Response::Decision(true)) => Typed(q),
                    (Typed(_), Response::Decision(true)) => Truncated,
                    (Truncated, Response::Decision(false)) => Retry,
                    _ => panic!("unexpected registration or submission response"),
                }
            }
            fn prepared(self, request: Option<Request>) -> Self {
                match (self, request) {
                    (Prepare, Some(q)) => Bytes(Rc::new(q)),
                    (Retry, None) => Denied,
                    _ => panic!("unexpected local attempt result"),
                }
            }
        }

        for indexed in [false, true] {
            let key = PublicKey::new(vec![empty(); D * 16], vec![empty(); 13]).unwrap();
            let mut service = key.registered_service_with_retries(
                StdRng::from_seed([21; 32]),
                1,
                3 * SUBMIT + 4,
                0,
            );
            let mut pool = [StdRng::from_seed([65; 32])];
            let mut run = |state, fuel| {
                if measured {
                    let (next, report) = if indexed {
                        service.measure_indexed(&mut pool, state, fuel)
                    } else {
                        service.measure_serial(&mut pool[0], state, fuel)
                    };
                    let t = report.ticks();
                    (
                        next,
                        clock::Ticks {
                            steps: t.steps,
                            keys: t.keys,
                            calls: t.calls,
                        },
                        Some(report),
                    )
                } else {
                    let (next, ticks) = if indexed {
                        service.run_indexed(&mut pool, state, fuel)
                    } else {
                        service.run_serial(&mut pool[0], state, fuel)
                    };
                    (next, ticks, None)
                }
            };
            let (state, used, opened) = run(Start, 4);
            assert!(matches!(state, Some(Prepare)));
            assert_eq!(
                used,
                clock::Ticks {
                    steps: 1,
                    keys: 1,
                    calls: 2
                }
            );
            let first = used;
            let (state, used, closed) = run(state.unwrap(), u128::MAX);
            assert!(state.is_none());
            assert_eq!(
                used,
                clock::Ticks {
                    steps: 0,
                    keys: 0,
                    calls: 6
                }
            );
            assert_eq!(service.remaining(), 0);
            let bill = service.work();
            let sum = first.checked_sum(&used).unwrap();
            let price = service.program_cost(&sum, b"code", 17);
            let expected = 4 + 17 + 10 + (3 * SUBMIT + 4) + (3 + 140) + bill.offered.low as u128;
            if measured {
                let opened = opened.unwrap();
                let closed = closed.unwrap();
                assert_eq!((opened.decoded(), opened.prepaid()), (4, 4));
                assert_eq!((closed.decoded(), closed.prepaid()), (6, 3 * SUBMIT));
                let a = opened.payload().as_ref().unwrap();
                let b = closed.payload().as_ref().unwrap();
                // Both the typed and encoded submissions carry the same
                // proof. A third submission is truncated to zero bytes.
                let n = bill.offered.low as u128;
                assert_eq!(a.sent.low, 3 + 8 * 1458);
                assert_eq!(a.received.low, 140 + 32 + 95 * 64);
                // The final denied read still sends its three input bytes.
                assert_eq!(b.sent.low, 3 * 8 * (1458 + 729) + 2 * n + 3);
                assert_eq!(b.received.low, 8 * 729 + n + 3);
                let total = a.checked_sum(b).unwrap();
                assert_eq!((total.sent.high, total.received.high), (0, 0));
                assert_eq!(total.sent.low, a.sent.low + b.sent.low);
                assert_eq!(total.received.low, a.received.low + b.received.low);
                let combined = opened.checked_sum(&closed).unwrap();
                assert_eq!(combined.ticks(), &sum);
                let measured = combined.program_cost(b"code", 17).unwrap();
                let exact = 10 + (3 * SUBMIT + 4) + 4 + 17 + total.sent.low + total.received.low;
                assert_eq!((measured.high, measured.low), (0, exact));
                assert_eq!(
                    exact - expected,
                    total.sent.low + total.received.low - 143 - n
                );
            }
            assert_eq!(bill.offered.high, 0);
            assert_eq!((price.high, price.low), (0, expected));
            assert_eq!(
                (
                    bill.reads,
                    bill.registrations,
                    bill.installations,
                    bill.submissions
                ),
                (1, 1, 1, 3)
            );
            assert_eq!(service.capped_resources().unwrap().private.attempts, 1);
        }
    }

    struct Bound(u64, Salt);

    impl kernel::InstalledVerifier<bool> for Bound {
        fn binding(&self) -> (u64, Salt) {
            (self.0, self.1)
        }
        fn accepts(&self, request: &bool) -> bool {
            assert!(*request, "invalid routes must not call the verifier");
            true
        }
    }

    #[test]
    fn dispatch_requires_the_complete_online_domain() {
        let salt = [9; 32];
        let entries = [None, Some(Bound(1, salt)), Some(Bound(1, salt))];
        let test = |d| kernel::verify_installed(d, &entries, &false);
        assert!(!test(Domain::Key));
        assert!(!test(Domain::Setup(1, salt)));
        assert!(!test(Domain::Online(u64::MAX, salt)));
        assert!(!test(Domain::Online(0, salt)));
        assert!(!test(Domain::Online(2, salt)));
        for i in 0..32 {
            let mut wrong = salt;
            wrong[i] ^= 1;
            assert!(!test(Domain::Online(1, wrong)));
        }
        assert!(kernel::verify_installed(
            Domain::Online(1, salt),
            &entries,
            &true
        ));
    }

    #[test]
    fn typed_submission_checks_words_end_of_input_and_prefix_allocation() {
        use super::super::MODULUS;
        use kernel::transport::{Storage, decode_fields};

        // One tag with an empty label and payload, then an empty body.
        let mut bytes = vec![0; 17 + 5682];
        bytes[0] = 17;
        let mut pair = [0; 1458];
        pair[1457] = MODULUS - 1;
        let mut output = [0; 729];
        output[728] = MODULUS - 1;
        let q = RegisteredSubmission::from_fields(pair, output, &bytes).unwrap();
        assert_eq!(q.inputs.words(), &pair);
        assert_eq!(q.request.output.words(), &output);
        assert_eq!(q.request.proof.to_bytes().unwrap(), bytes);

        // All vector counts in this body are zero. Only the final prefix
        // copy asks to reserve 17 elements.
        struct NoPrefix;
        impl Storage for NoPrefix {
            fn empty<T>(count: usize) -> Option<Vec<T>> {
                (count != 17).then(|| Vec::with_capacity(count))
            }
        }
        assert!(decode_fields::<NoPrefix>(&bytes).is_none());
        pair[1457] += 1;
        assert!(RegisteredSubmission::from_fields(pair, output, &bytes).is_none());
        pair[1457] -= 1;
        output[728] += 1;
        assert!(RegisteredSubmission::from_fields(pair, output, &bytes).is_none());
        output[728] -= 1;
        bytes.push(0);
        assert!(RegisteredSubmission::from_fields(pair, output, &bytes).is_none());
    }

    #[test]
    fn prepaid_decoder_consumes_exactly_one_bounded_record() {
        // Vary only the installed frame length across the admission limit.
        let wire = |n: usize| {
            let mut bytes = (n as u64).to_le_bytes().to_vec();
            bytes.push(0);
            bytes.extend(0u64.to_le_bytes());
            bytes.extend(((n - 17) as u64).to_le_bytes());
            bytes.resize(8 + n + 5674, 0);
            bytes
        };
        let output = [7; 729];
        let decode =
            |prior: &[u8], data: &[u8]| kernel::transport::response(&output, prior, &output, data);
        for n in [17, 532009 - 5682, 532010 - 5682] {
            let bytes = wire(n);
            let prior = &bytes[8..8 + n];
            let fields = body::Fields::from_bytes(&bytes).unwrap();
            let parsed = decode(prior, &bytes);
            if bytes.len() > 532009 {
                assert!(parsed.is_none());
                continue;
            }
            assert_eq!(parsed.unwrap().to_bytes(), fields.body.to_bytes());
            assert!(decode(&prior[1..], &bytes).is_none());
            assert!(decode(prior, &bytes[..8 + n - 1]).is_none());
            assert!(decode(prior, &bytes[..bytes.len() - 1]).is_none());
            let mut invalid = bytes.clone();
            invalid[8 + n - 1] ^= 1;
            assert!(decode(prior, &invalid).is_none());
            invalid[8 + n - 1] ^= 1;
            invalid[8 + n + 3514..8 + n + 3522].fill(255);
            assert!(decode(prior, &invalid).is_none());
            let mut tail = bytes.clone();
            tail.push(0);
            assert!(decode(prior, &tail).is_none());
        }
    }

    #[test]
    #[ignore = "two full registered jobs and adaptive submissions, run in release mode"]
    fn adaptive_submissions() {
        use super::super::{D, MODULUS, empty};
        use crate::v13::native::ClaimedOutput;

        const SUBMIT: u128 = 110_580_000_000_001;
        let key = PublicKey::new(vec![empty(); D * 16], vec![empty(); 13]).unwrap();
        let mut service =
            key.registered_service_with_retries(StdRng::from_seed([21; 32]), 3, 23 * SUBMIT + 8, 0);
        assert_eq!(service.capped_work().unwrap().0.attempts, 0);
        assert_eq!(service.capped_oracle_work().unwrap().commands, 0);
        assert_eq!(service.capped_work_bound().unwrap().commands, 1_052_699);
        assert_eq!(service.capped_mining_work().unwrap().searches, 0);
        let mut rng = StdRng::from_seed([65; 32]);
        let input = [0u64; 1458];
        let pair = Pair::new(input).unwrap();
        let mut other = input;
        other[0] += 1;
        let mut before = rng.clone();
        assert!(service.prove_registered(0, &mut rng).is_none());
        assert!(service.prove_registered(3, &mut rng).is_none());
        assert_eq!(rng.next_u64(), before.next_u64());

        for i in 0..2 {
            assert!(matches!(
                service.register_pair(i, pair.clone()),
                Some(Response::Issued(_, _))
            ));
        }
        let first = service.prove_registered(0, &mut rng).unwrap();
        let mut untouched = rng.clone();
        assert!(service.prove_registered(0, &mut rng).is_none());
        assert_eq!(rng.next_u64(), untouched.next_u64());
        assert!(matches!(
            service
                .execute::<RegisteredSubmission>(0, Command::Register(Pair::new(other).unwrap())),
            Some(Response::Invalid)
        ));
        let bytes = first.proof.to_bytes().unwrap();
        let output = *first.output.words();
        let mut bad = output;
        bad[728] = MODULUS;
        assert!(RegisteredSubmission::from_fields(input, bad, &bytes).is_none());
        assert!(RegisteredSubmission::from_fields(input, output, &bytes[1..]).is_none());
        let submit = || RegisteredSubmission::from_fields(input, output, &bytes).unwrap();
        assert_eq!(service.remaining(), 23 * SUBMIT + 2);
        assert!(matches!(
            service.submit_bytes(2, &input, &bad, &[]),
            Some(Response::Invalid)
        ));
        let raw = |s: &mut InstalledService<StdRng>,
                   i,
                   x: &[u64; 1458],
                   y: &[u64; 729],
                   data: &[u8],
                   expected| {
            let prior = s.remaining();
            let reply = s.submit_bytes(i, x, y, data);
            assert!(matches!(reply, Some(Response::Decision(value)) if value == expected));
            assert_eq!(s.remaining(), prior - SUBMIT);
        };
        raw(&mut service, 1, &input, &output, &bytes, false);
        raw(&mut service, 0, &input, &output, &bytes, true);
        raw(&mut service, 0, &other, &output, &bytes, false);
        raw(&mut service, 0, &input, &bad, &bytes, false);
        raw(&mut service, 0, &input, &output, &[], false);
        raw(&mut service, 0, &input, &output, &vec![0; 532010], false);
        raw(
            &mut service,
            0,
            &input,
            &output,
            &bytes[..bytes.len() - 1],
            false,
        );
        for pos in [0, 8, 8 + first.proof.prefix.len()] {
            let mut changed = bytes.clone();
            changed[pos] ^= 1;
            raw(&mut service, 0, &input, &output, &changed, false);
        }
        assert_eq!(service.remaining(), 12 * SUBMIT + 2);
        assert!(matches!(
            service.execute(2, Command::Submit(submit())),
            Some(Response::Invalid)
        ));
        let decision = |s: &mut InstalledService<StdRng>, i, candidate, expected| {
            let prior = s.remaining();
            let reply = s.execute(i, Command::Submit(candidate));
            assert!(matches!(reply, Some(Response::Decision(value)) if value == expected));
            assert_eq!(s.remaining(), prior - SUBMIT);
        };
        decision(&mut service, 1, submit(), false);
        decision(&mut service, 0, submit(), true);
        let mut read = [0u8; 64];
        service.read(b"shared history", &mut read).unwrap();
        let mut mismatch = submit();
        mismatch.inputs = Pair::new(other).unwrap();
        decision(&mut service, 0, mismatch, false);
        let mut invalid = submit();
        bad[728] = output[728] ^ 1;
        invalid.request.output = ClaimedOutput::new(bad).unwrap();
        decision(&mut service, 0, invalid, false);
        let mut changed = submit();
        changed.request.proof.prefix[0] ^= 1;
        decision(&mut service, 0, changed, false);

        let mut streams = [66, 67, 68].map(|x| StdRng::from_seed([x; 32]));
        let peek = |s: &[StdRng; 3]| (*s).clone().map(|mut r| r.next_u64());
        let original = peek(&streams);
        assert!(service.prove_indexed(0, &mut streams).is_none());
        assert!(service.prove_indexed(1, &mut streams[..1]).is_none());
        assert!(service.prove_indexed(2, &mut streams).is_none());
        assert_eq!(peek(&streams), original);
        let second = service.prove_indexed(1, &mut streams).unwrap();
        let after = peek(&streams);
        assert_eq!(after[0], original[0]);
        assert_ne!(after[1], original[1]);
        assert_eq!(after[2], original[2]);
        assert!(service.prove_indexed(1, &mut streams).is_none());
        assert_eq!(peek(&streams), after);
        let wire = second.proof.to_bytes().unwrap();
        let again =
            || RegisteredSubmission::from_fields(input, *second.output.words(), &wire).unwrap();
        raw(&mut service, 0, &input, second.output.words(), &wire, false);
        raw(&mut service, 1, &input, second.output.words(), &wire, true);
        decision(&mut service, 1, again(), true);
        decision(&mut service, 0, again(), false);
        decision(&mut service, 1, submit(), false);
        decision(&mut service, 0, submit(), true);
        assert_eq!(service.remaining(), 0);
        assert!(service.submit_bytes(0, &input, &output, &bytes).is_none());
        assert!(service.execute(0, Command::Submit(submit())).is_none());
        assert!(service.proving_input(0).is_none());
        assert!(service.prove_registered(1, &mut rng).is_none());
        assert!(service.read(b"shared history", &mut read).is_none());
        let w = service.work();
        assert_eq!((w.reads, w.registrations, w.installations), (1, 3, 2));
        assert_eq!((w.submissions, w.encoded), (23, 13));
        assert_eq!(
            (w.raw_input.low, w.raw_output.low, w.raw_blocks.low),
            (14, 64, 1)
        );
        assert_eq!(w.eligible, (8 * bytes.len() - 1 + 2 * wire.len()) as u128);
        assert_eq!(
            (w.offered.high, w.offered.low as u128),
            (0, w.eligible + 532010)
        );
        let (private, capped_transforms) = service.capped_work().unwrap();
        assert_eq!(capped_transforms.evaluations, 4);
        assert_eq!(private.words, service.private_work_bound(0).words);
        assert_eq!(private.attempts, 2);
        assert_eq!(private.words, 28_008_624);
        assert_eq!(service.private_work_bound(1).candidate_bytes, 336_103_488);
        let transforms = service.transform_work_bound(1);
        assert_eq!(transforms.evaluations, 5);
        assert_eq!(transforms.digit_forwards, 58_305);
        assert_eq!(transforms.multiply_adds, 119_408_640);
        let b = service.work_bound();
        assert_eq!(b.commands, 566_254_792);
        assert_eq!((b.input_bytes.high, b.input_bytes.low), (0, 55_578_477_413));
        assert_eq!(
            (b.output_bytes.high, b.output_bytes.low),
            (0, 36_238_950_840)
        );
        assert_eq!((b.rate_blocks.high, b.rate_blocks.low), (0, 588_540_025));
        assert_eq!((b.nonce_tests, b.scalar_trials), (559_939_584, 10_944));
        assert_eq!((b.proof_bytes, b.salt_bytes), (1_064_018, 64));
    }

    #[test]
    fn per_slot_words_advance_even_when_preparation_fails() {
        use kernel::control::{ProvingKey, indexed};
        struct Key;
        impl ProvingKey<u64, u64, u64, u64, u64> for Key {
            fn produce(
                &self,
                counter: &mut u64,
                slot: u64,
                pair: &u64,
                salt: Salt,
                packet: &u64,
            ) -> Option<(u64, u64)> {
                *counter += 1;
                assert_eq!(slot, 1);
                assert_eq!(salt, [9; 32]);
                if *counter == 1 {
                    None
                } else {
                    Some((*pair, *packet))
                }
            }
        }
        let mut streams = [3, 0, 7];
        for slot in [3, 1 << 32, u64::MAX] {
            assert_eq!(indexed(&Key, &mut streams, slot, &4, [9; 32], &5), None);
        }
        assert_eq!(streams, [3, 0, 7]);
        assert_eq!(indexed(&Key, &mut streams, 1, &4, [9; 32], &5), None);
        assert_eq!(streams, [3, 1, 7]);
        assert_eq!(
            indexed(&Key, &mut streams, 1, &4, [9; 32], &5),
            Some((4, 5))
        );
        assert_eq!(streams, [3, 2, 7]);
    }

    #[test]
    fn preparation_is_local_and_retryable() {
        use kernel::control::{Installer, open, prepare};

        struct Attempt(usize);
        impl Installer<u32, u32, u32, u64> for Attempt {
            fn make(&mut self, i: u64, pair: &u32, salt: Salt, packet: &u32) -> Option<(u32, u64)> {
                self.0 += 1;
                assert_eq!((i, *pair, salt, *packet), (1, 9, [7; 32], 14));
                (self.0 == 2).then_some((37, i))
            }
        }

        let mut account = open(0);
        let slots = [None, Some((9, [7; 32], 14)), None];
        let mut entries = [None, None, Some(5)];
        let mut prover = Attempt(0);
        account.stopped = true;
        assert_eq!(
            prepare(&account, &slots, &mut entries, 1, &mut prover),
            None
        );
        account.stopped = false;
        for index in [0, 2, 3, usize::MAX] {
            assert_eq!(
                prepare(&account, &slots, &mut entries, index, &mut prover),
                None
            );
        }
        assert_eq!(
            prepare(&account, &slots[..1], &mut entries, 1, &mut prover),
            None
        );
        assert_eq!(
            prepare(&account, &slots, &mut entries[..1], 1, &mut prover),
            None
        );
        assert_eq!(prover.0, 0);
        assert_eq!(
            prepare(&account, &slots, &mut entries, 1, &mut prover),
            None
        );
        assert_eq!(entries, [None, None, Some(5)]);
        assert_eq!(
            prepare(&account, &slots, &mut entries, 1, &mut prover),
            Some(37)
        );
        assert_eq!(
            prepare(&account, &slots, &mut entries, 1, &mut prover),
            None
        );
        assert_eq!(entries, [None, Some(1), Some(5)]);
        assert_eq!(prover.0, 2);
    }

    #[test]
    fn missing_stream_does_not_spend_the_first_try_or_a_retry() {
        use kernel::control::{Installer, open};
        struct Attempts(u32);
        impl Installer<u8, u8, u32, u8> for Attempts {
            fn make(&mut self, slot: u64, _: &u8, _: Salt, packet: &u8) -> Option<(u32, u8)> {
                assert_eq!(slot, 1);
                self.0 += 1;
                (self.0 == 2).then_some((self.0, *packet))
            }
        }
        let slots = [None, Some((1, [3; 32], 8))];
        for cap in [Some(1), None] {
            let account = open(4);
            let (mut entries, mut policy) = retry::initialize(slots.len(), cap);
            let mut state = Attempts(0);
            for (available, calls, issued) in [
                (Some(0), 0, None),
                (Some(1), 0, None),
                (Some(2), 1, None),
                (Some(1), 1, None),
                (None, 2, Some(2)),
                (Some(2), 2, None),
            ] {
                let (result, next) = retry::invoke(
                    &account,
                    &slots,
                    &mut entries,
                    1,
                    &mut policy,
                    available,
                    state,
                );
                assert_eq!(result, issued);
                assert_eq!(next.0, calls);
                assert_eq!(entries, [None, (calls == 2).then_some(8)]);
                assert_eq!(retry::allowance(&policy), cap);
                state = next;
            }
        }
    }

    #[test]
    fn start_aligns_empty_registry_and_cache() {
        struct Packet;
        for count in [0, 1, 65, 4097] {
            let (slots, account) = kernel::control::start::<u64, Packet>(count, u128::MAX);
            assert_eq!(slots.len(), count);
            assert!(slots.iter().all(Option::is_none));
            assert_eq!(account.balance, u128::MAX);
            assert!(!account.stopped);
            assert_eq!(account.work.installations, 0);
            for cap in [None, Some(0), Some(u64::MAX)] {
                let (cache, policy) = retry::initialize::<Packet>(count, cap);
                assert_eq!(cache.len(), slots.len());
                assert!(cache.iter().all(Option::is_none));
                assert_eq!(retry::allowance(&policy), cap);
            }
        }
    }

    #[test]
    fn public_bounds_use_only_the_initial_allowance() {
        use kernel::control::{Installer, open};
        struct Fail;
        impl Installer<u8, u8, u8, u8> for Fail {
            fn make(&mut self, _: u64, _: &u8, _: Salt, _: &u8) -> Option<(u8, u8)> {
                None
            }
        }
        let mut account = open(2);
        account.work.installations = 1;
        let slots = [Some((1, [3; 32], 0))];
        let mut entries = [None];
        for cap in [0, 1, u64::MAX] {
            let mut policy = Some(RetryLimit::new(1, cap));
            for _ in 0..3 {
                let w = &account.work;
                let (private, transforms) = retry::capped_work(&policy, w).unwrap();
                let mining = retry::capped_mining_work(&policy, w).unwrap();
                let oracle = retry::capped_oracle_work(&policy, w).unwrap();
                let all = retry::capped_work_bound(&policy, w).unwrap();
                let unified = kernel::resources::collect(1, &policy, w).unwrap();
                assert_eq!(unified.total.commands, all.commands);
                assert_eq!(unified.native.scalings, 1024 * transforms.inverses);
                let reserve = u128::from(cap) + 1;
                assert_eq!(private.attempts, reserve);
                assert_eq!(transforms.evaluations, reserve + 1);
                assert_eq!(mining.searches, 4 * reserve);
                assert_eq!(oracle.attempts, reserve);
                assert_eq!(all.commands, 1_052_699 + 2_105_390 + oracle.commands);
                assert_eq!(all.nonce_tests, mining.nonce_tests);
                assert!(
                    retry::install(&account, &slots, &mut entries, 0, &mut policy, Fail)
                        .0
                        .is_none()
                );
            }
        }
    }

    #[test]
    fn retry_storage_matches_the_live_controller() {
        use kernel::control::{Capped, Installer, open, prepare};
        #[derive(Debug, Default, PartialEq)]
        struct Calls(Vec<u64>);
        impl Installer<u8, u8, u8, u8> for Calls {
            fn make(&mut self, i: u64, _: &u8, _: Salt, _: &u8) -> Option<(u8, u8)> {
                self.0.push(i);
                (i == 1 && self.0.len() > 1).then_some((4, 5))
            }
        }
        let slots = [Some((1, [3; 32], 0)), Some((2, [4; 32], 0)), None];
        for cap in [None, Some(0), Some(2), Some(u64::MAX)] {
            let mut live = Capped {
                used: vec![false; slots.len()],
                retries: cap.unwrap_or_default(),
                inner: Calls::default(),
            };
            let mut policy = cap.map(|value| RetryLimit::new(slots.len(), value));
            let mut caller = Calls::default();
            let mut actual = [None; 3];
            let mut expected = actual;
            let mut account = open(2);
            for i in [usize::MAX, 2, 0, 0, 1, 0, 1, 0, 0] {
                let predicted = if cap.is_some() {
                    prepare(&account, &slots, &mut expected, i, &mut live)
                } else {
                    prepare(&account, &slots, &mut expected, i, &mut live.inner)
                };
                let (published, next) =
                    retry::install(&account, &slots, &mut actual, i, &mut policy, caller);
                caller = next;
                assert_eq!(published, predicted);
                assert_eq!(caller, live.inner);
                assert_eq!(actual, expected);
                assert_eq!(retry::allowance(&policy), cap);
                if i == 1 && actual[1].is_some() && caller.0.len() >= 4 {
                    account.stopped = true;
                }
            }
        }
    }

    #[test]
    #[cfg(panic = "unwind")]
    fn interrupted_local_prover_closes_the_retry_path() {
        use kernel::control::{Installer, open};
        struct Interrupted;
        impl Installer<u8, u8, u8, u8> for Interrupted {
            fn make(&mut self, _: u64, _: &u8, _: Salt, _: &u8) -> Option<(u8, u8)> {
                panic!("interrupted local proof")
            }
        }
        let mut policy = Some(RetryLimit::new(2, 1));
        let mut entries = [None; 2];
        let slots = [Some((1, [3; 32], 0)), Some((2, [4; 32], 0))];
        let account = open(2);
        let halted = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            retry::install(&account, &slots, &mut entries, 0, &mut policy, Interrupted)
        }));
        assert!(halted.is_err());
        for i in 0..2 {
            assert_eq!(
                retry::install(&account, &slots, &mut entries, i, &mut policy, Interrupted).0,
                None
            );
        }
        assert_eq!(entries, [None; 2]);
        assert_eq!(retry::allowance(&policy), Some(1));
    }

    #[test]
    fn exhausted_retries_leave_first_attempts_on_other_slots() {
        use kernel::control::{Capped, Installer, open, prepare};

        struct Decline(Vec<u64>);
        impl Installer<u8, u8, u8, u8> for Decline {
            fn make(&mut self, i: u64, _: &u8, _: Salt, _: &u8) -> Option<(u8, u8)> {
                self.0.push(i);
                (i == 2).then_some((9, 8))
            }
        }
        for cap in [0, 1, 3] {
            let mut attempt = Capped {
                used: vec![false; 4],
                retries: cap,
                inner: Decline(Vec::new()),
            };
            let mut account = open(9);
            let slots = [
                Some((5, [6; 32], 7)),
                Some((5, [6; 32], 8)),
                Some((6, [0; 32], 7)),
                None,
            ];
            let mut entries = [None, None, None, None];
            account.stopped = true;
            assert_eq!(
                prepare(&account, &slots, &mut entries, 1, &mut attempt),
                None
            );
            account.stopped = false;
            for i in [3, 4, usize::MAX] {
                assert_eq!(
                    prepare(&account, &slots, &mut entries, i, &mut attempt),
                    None
                );
            }
            assert_eq!(attempt.make(u64::MAX, &1, [0; 32], &1), None);
            assert_eq!(attempt.used, [false; 4]);
            for _ in 0..cap + 3 {
                assert_eq!(
                    prepare(&account, &slots, &mut entries, 0, &mut attempt),
                    None
                );
            }
            assert_eq!(attempt.retries, 0);
            assert_eq!(attempt.inner.0, vec![0; cap as usize + 1]);
            for _ in 0..2 {
                assert_eq!(
                    prepare(&account, &slots, &mut entries, 1, &mut attempt),
                    None
                );
            }
            assert_eq!(
                prepare(&account, &slots, &mut entries, 2, &mut attempt),
                Some(9)
            );
            assert_eq!(
                prepare(&account, &slots, &mut entries, 2, &mut attempt),
                None
            );
            assert_eq!(&attempt.inner.0[cap as usize + 1..], &[1, 2]);
            assert_eq!(entries, [None, None, Some(8), None]);
            assert_eq!(attempt.used, [true, true, true, false]);
            assert_eq!(account.balance, 9);
        }
    }

    #[test]
    #[ignore = "commit a full registered key in release mode"]
    fn uncapped_service_has_no_finite_retry_report() {
        use super::super::{D, empty};
        let key = PublicKey::new(vec![empty(); D * 16], vec![empty(); 13]).unwrap();
        let service = key.registered_service(StdRng::from_seed([37; 32]), 1, 2);
        assert!(service.capped_work().is_none());
        assert!(service.capped_mining_work().is_none());
        assert!(service.capped_oracle_work().is_none());
        assert!(service.capped_work_bound().is_none());
        assert!(service.capped_resources().is_none());
        assert_eq!(service.work_bound().commands, 1_052_699);
    }

    #[test]
    #[ignore = "force two early failures on a full registered slot in release mode"]
    fn preparation_limit_is_shared_by_private_streams() {
        use super::super::{D, empty};

        struct Exhaust(usize);
        impl CryptoRng for Exhaust {}
        impl RngCore for Exhaust {
            fn next_u64(&mut self) -> u64 {
                self.0 += 1;
                u64::MAX
            }
            fn next_u32(&mut self) -> u32 {
                unreachable!()
            }
            fn fill_bytes(&mut self, _: &mut [u8]) {
                unreachable!()
            }
        }

        let key = PublicKey::new(vec![empty(); D * 16], vec![empty(); 13]).unwrap();
        let mut s = key.registered_service_with_retries(StdRng::from_seed([29; 32]), 1, 2, 1);
        s.register_pair(0, Pair::new([0; 1458]).unwrap()).unwrap();
        let mut stream = Exhaust(0);
        let mut bank = [Exhaust(0)];
        for _ in 0..3 {
            assert!(s.prove_indexed(0, &mut bank[..0]).is_none());
            assert!(s.prove_registered(0, &mut stream).is_none());
            assert!(s.prove_indexed(0, &mut bank).is_none());
            assert_eq!((stream.0, bank[0].0), (6, 6));
            let (private, transforms) = s.capped_work().unwrap();
            assert_eq!((private.attempts, transforms.evaluations), (2, 3));
            let mining = s.capped_mining_work().unwrap();
            assert_eq!((mining.searches, mining.nonce_tests), (8, 559_939_584));
            let oracle = s.capped_oracle_work().unwrap();
            assert_eq!(
                (oracle.attempts, oracle.nonce_tests),
                (private.attempts, mining.nonce_tests)
            );
            let full = s.capped_work_bound().unwrap();
            assert_eq!(full.commands, 1_052_699 + 2_105_390 + oracle.commands);
            assert_eq!(full.scalar_trials, private.attempts * 5_472);
            let snapshot = s.capped_resources().unwrap();
            assert_eq!(snapshot.slots, 1);
            assert_eq!(snapshot.remote.prepaid, s.remote_work().prepaid);
            assert_eq!(snapshot.private.words, private.words);
            assert_eq!(snapshot.transforms.evaluations, transforms.evaluations);
            assert_eq!(
                snapshot.native.butterflies,
                transforms.native_ntt_work().unwrap().butterflies
            );
            assert_eq!(snapshot.mining.searches, mining.searches);
            assert_eq!(snapshot.oracles.input_bytes, oracle.input_bytes);
            assert_eq!(snapshot.total.commands, full.commands);
            assert_eq!(snapshot.total.rate_blocks.high, full.rate_blocks.high);
            assert_eq!(snapshot.total.rate_blocks.low, full.rate_blocks.low);
            assert_eq!((s.work().installations, s.remaining()), (1, 0));
        }
    }
}
