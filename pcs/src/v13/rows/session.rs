//! One trusted installation per registered slot. Only registration, public
//! oracle reads and submissions belong to the remote interface.
use super::kernel::Submitted;
use super::{Native, Packet, Pair, PublicKey, Registered, kernel};
use crate::v13::gate::RegisteredVerifier;
use crate::v13::native::{RegisteredRequest, RegisteredSubmission};
use crate::v13::{Backend, Command, Domain, Response, Salt, Service, body};
use rand::CryptoRng;

type Request = RegisteredRequest<body::Fields>;

/// Opaque verifier state. The installation path borrows the very same
/// key, pair, salt and packet that registration placed in the service.
pub struct PreparedVerifiers {
    entries: Vec<Option<Box<RegisteredVerifier>>>,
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
        let entries = std::iter::repeat_with(|| None).take(count).collect();
        Service::new(
            self.register(PreparedVerifiers { entries }),
            rng,
            count,
            balance,
        )
    }
}

impl kernel::InstalledVerifier<Request> for Box<RegisteredVerifier> {
    fn binding(&self) -> (u64, Salt) {
        self.registration()
    }

    fn accepts(&self, request: &Request) -> bool {
        self.verify_response(request).is_some()
    }
}

impl Backend<Pair, Packet, RegisteredSubmission> for Registered<Native<PreparedVerifiers>> {
    fn packet(&self, domain: Domain, inputs: &Pair) -> Packet {
        let setup = domain.shake();
        self.packet_from_roots(&setup, self.tables().session_roots(&setup, inputs))
    }

    fn matches_pair(&self, pair: &Pair, request: &RegisteredSubmission) -> bool {
        kernel::same_inputs(pair.words(), request.inputs.words())
    }

    fn verify(
        &self,
        domain: Domain,
        _pair: &Pair,
        _packet: &Packet,
        submission: &RegisteredSubmission,
    ) -> bool {
        // Only dispatch selects the stored pair and packet. They never
        // change after installation, including on a duplicate register.
        kernel::verify_installed(domain, &self.tables().verifier.entries, &submission.request)
    }
}

impl Backend<Pair, Packet, Submitted<'_>> for Registered<Native<PreparedVerifiers>> {
    fn packet(&self, domain: Domain, inputs: &Pair) -> Packet {
        <Self as Backend<Pair, Packet, RegisteredSubmission>>::packet(self, domain, inputs)
    }

    fn matches_pair(&self, pair: &Pair, request: &Submitted<'_>) -> bool {
        kernel::matches_submitted(pair.words(), request)
    }

    fn verify(
        &self,
        domain: Domain,
        _pair: &Pair,
        _packet: &Packet,
        submission: &Submitted<'_>,
    ) -> bool {
        kernel::verify_installed(domain, &self.tables().verifier.entries, submission)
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
        let reply = kernel::control::submit(
            &self.backend,
            &mut self.rng,
            &mut self.account,
            &mut self.slots,
            index,
            Submitted {
                inputs,
                output,
                fields,
            },
        )?;
        kernel::control::response(&self.slots, index, reply)
    }

    /// Trusted local proving operation outside the prepaid remote interface.
    /// Build and install once, returning only the public request. No proof,
    /// table, decoder, packet or salt is imported from a submitting peer.
    /// A failed attempt leaves the slot available for a fresh attempt.
    pub fn prove_registered<P: CryptoRng>(&mut self, index: usize, rng: &mut P) -> Option<Request> {
        let tables = self.backend.tables_mut();
        kernel::control::prepare(
            &self.account,
            &self.slots,
            &mut tables.verifier.entries,
            index,
            &mut super::registered::LocalProver {
                key: &tables.key,
                rng,
            },
        )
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
        let tables = self.backend.tables_mut();
        kernel::control::prepare(
            &self.account,
            &self.slots,
            &mut tables.verifier.entries,
            index,
            &mut super::registered::IndexedProver {
                key: &tables.key,
                streams,
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{RngCore, SeedableRng, rngs::StdRng};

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
        let mut service = key.registered_service(StdRng::from_seed([21; 32]), 3, 23 * SUBMIT + 8);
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
        let private = service.private_work_bound(0);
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
}
