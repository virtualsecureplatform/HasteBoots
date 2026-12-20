//! One trusted installation per registered slot. Only registration, public
//! oracle reads and typed submissions belong to the remote interface.
use super::{Native, Packet, Pair, PublicKey, Registered, kernel};
use crate::v13::gate::RegisteredVerifier;
use crate::v13::native::{RegisteredRequest, RegisteredSubmission};
use crate::v13::{Backend, Domain, Salt, Service, body};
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

impl<R: CryptoRng> InstalledService<R> {
    /// Trusted local proving operation outside the prepaid remote interface.
    /// Build and install once, returning only the public request. No proof,
    /// table, decoder, packet or salt is imported from a submitting peer.
    /// A failed attempt leaves the slot available for a fresh attempt.
    pub fn prove_registered<P: CryptoRng>(&mut self, index: usize, rng: &mut P) -> Option<Request> {
        if self.backend.tables().verifier.entries.get(index)?.is_some() {
            return None;
        }
        let input = self.proving_input(index)?;
        let (request, verifier) = input.evaluate().prove_with_verifier(rng)?;
        self.backend.tables_mut().verifier.entries[index] = Some(Box::new(verifier));
        Some(request)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v13::{Command, Response};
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
    #[ignore = "two full registered jobs and adaptive submissions, run in release mode"]
    fn adaptive_submissions() {
        use super::super::{D, MODULUS, empty};
        use crate::v13::native::ClaimedOutput;

        const SUBMIT: u128 = 110_580_000_000_001;
        let key = PublicKey::new(vec![empty(); D * 16], vec![empty(); 13]).unwrap();
        let mut service = key.registered_service(StdRng::from_seed([21; 32]), 3, 10 * SUBMIT + 8);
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
                service.execute::<RegisteredSubmission>(i, Command::Register(pair.clone())),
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
        assert_eq!(service.remaining(), 10 * SUBMIT + 2);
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

        let second = service.prove_registered(1, &mut rng).unwrap();
        let wire = second.proof.to_bytes().unwrap();
        let again =
            || RegisteredSubmission::from_fields(input, *second.output.words(), &wire).unwrap();
        decision(&mut service, 1, again(), true);
        decision(&mut service, 0, again(), false);
        decision(&mut service, 1, submit(), false);
        decision(&mut service, 0, submit(), true);
        assert_eq!(service.remaining(), 0);
        assert!(service.execute(0, Command::Submit(submit())).is_none());
        assert!(service.proving_input(0).is_none());
        assert!(service.prove_registered(1, &mut rng).is_none());
        assert!(service.read(b"shared history", &mut read).is_none());
    }
}
