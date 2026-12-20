//! Public inputs and grouped commitments of the registered Goldilocks profile.

use super::kernel::{self, Backend, Domain, commitments, groups};
use crate::utils::hash::Digest512;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};

pub use kernel::retained::{ClaimedOutput, Pair, RegisteredRequest, RegisteredSubmission};

/// Proof inputs remaining after reconstructing the fixed commitment plan.
pub struct Plan<D> {
    /// Case, memory, encoded row banks and seed for the verifier.
    pub design: D,
    /// Framed header and typed multiplicity body.
    pub fields: super::body::Fields,
}

/// Submission payload with the fixed-profile commitment fields decoded.
pub type PlanRequest<D> = RegisteredRequest<Plan<D>>;

impl<D> RegisteredRequest<Plan<D>> {
    /// Validate the output and field framing before passing the proof to the
    /// online verifier. The verifier remains responsible for checking the design.
    pub fn from_plan(output: [u64; 729], design: D, fields: &[u8]) -> Option<Self> {
        Some(Self {
            output: ClaimedOutput::new(output)?,
            proof: Plan {
                design,
                fields: super::body::Fields::from_bytes(fields)?,
            },
        })
    }
}

/// A typed request. The backend owns the verification key and profile.
pub struct Submission<Q> {
    /// The inputs claimed by this request.
    pub inputs: Pair,
    /// Claimed output and proof supplied to the verifier.
    pub payload: Q,
}

impl RegisteredSubmission {
    /// Validate the canonical public words and parse the proof framing.
    /// This is a transport adapter. Charge each typed attempt through
    /// `Service::execute`, including unsuccessful verification attempts.
    pub fn from_fields(inputs: [u64; 1458], output: [u64; 729], fields: &[u8]) -> Option<Self> {
        Self::decode::<super::body_bytes::Fallible>(inputs, output, fields)
    }
}

/// Four tree roots before binding to public group positions.
pub type SessionRoots = commitments::SessionRoots<Digest512>;

/// Fixed public key and registration commitments in the original table order.
pub type Packet = commitments::Packet<Digest512>;

impl commitments::Digest for Digest512 {
    fn bytes(self) -> [u8; 64] {
        self.0
    }

    fn pack<const N: usize>(hashes: [[u8; 64]; N]) -> [Self; N] {
        hashes.map(Digest512)
    }

    fn unpack<const N: usize>(digests: &[Self; N]) -> [[u8; 64]; N] {
        digests.map(|d| d.0)
    }
}

/// Parameter digests from the Protocol 13 profile.
#[derive(Clone, Copy)]
pub struct Contexts {
    /// LiftWHIR at 21 variables.
    pub lift: Digest512,
    /// Plain WHIR at 11 variables.
    pub plain: Digest512,
}

impl Contexts {
    fn headers(&self) -> groups::Contexts {
        groups::Contexts {
            lift: self.lift.0,
            plain: self.plain.0,
        }
    }
}

/// Table construction and online verifier program for a fixed public key.
pub trait Tables<Q> {
    /// The program owns its state and receives only explicit oracle replies.
    type Verifier: kernel::Program<Query, Vec<u8>>;
    /// Derive the four joint trees on the registration tape.
    fn roots(&self, setup: &Shake256, inputs: &Pair) -> SessionRoots;
    /// Use the registered pair and the packet on the online tape.
    fn program(&self, inputs: &Pair, packet: &Packet, payload: &Q) -> Self::Verifier;
}

/// Instantiates the registry with canonical inputs and the concrete group schedule.
pub struct Registered<T> {
    tables: T,
    bound: commitments::BoundKey,
}

impl<T> Registered<T> {
    pub(super) fn tables(&self) -> &T {
        &self.tables
    }

    /// Supply trusted unslotted tree roots computed in the key domain.
    pub fn new(tables: T, contexts: Contexts, blind: Digest512, switch: Digest512) -> Self {
        Self::with_key(tables, contexts, &Domain::Key.shake(), blind, switch)
    }

    pub(super) fn from_bound(tables: T, bound: commitments::BoundKey) -> Self {
        Self { tables, bound }
    }

    fn with_key(
        tables: T,
        contexts: Contexts,
        key: &Shake256,
        blind: Digest512,
        switch: Digest512,
    ) -> Self {
        let bound = commitments::bind(key, contexts.headers(), blind.0, switch.0)
            .expect("fixed v13 key schedule");
        Self::from_bound(tables, bound)
    }

    pub(super) fn tables_mut(&mut self) -> &mut T {
        &mut self.tables
    }

    pub(super) fn bound(&self) -> &commitments::BoundKey {
        &self.bound
    }

    pub(super) fn packet_from_roots(&self, setup: &Shake256, roots: SessionRoots) -> Packet {
        self.bound
            .packet(setup, roots)
            .expect("fixed v13 registration schedule")
    }
}

impl<T: Tables<Q>, Q> Backend<Pair, Packet, Submission<Q>> for Registered<T> {
    fn packet(&self, domain: Domain, inputs: &Pair) -> Packet {
        let setup = domain.shake();
        self.packet_from_roots(&setup, self.tables.roots(&setup, inputs))
    }

    fn matches_pair(&self, inputs: &Pair, request: &Submission<Q>) -> bool {
        kernel::same_inputs(inputs.words(), request.inputs.words())
    }

    fn verify(
        &self,
        domain: Domain,
        inputs: &Pair,
        packet: &Packet,
        request: &Submission<Q>,
    ) -> bool {
        let program = self.tables.program(inputs, packet, &request.payload);
        kernel::check(&Online::new(domain.shake()), program)
    }
}

pub use super::kernel::PhaseQuery as Query;

struct Cursor {
    input: Vec<u8>,
    position: usize,
    reader: sha3::Shake256Reader,
}

struct Online {
    domain: Shake256,
    cursor: std::cell::RefCell<Option<Cursor>>,
}

impl Online {
    fn new(domain: Shake256) -> Self {
        Self {
            domain,
            cursor: std::cell::RefCell::new(None),
        }
    }

    fn open(&self, input: &[u8]) -> sha3::Shake256Reader {
        let mut hash = self.domain.clone();
        hash.update(input);
        hash.finalize_xof()
    }
}

impl kernel::Oracle<Query, Vec<u8>> for Online {
    fn answer(&self, message: Query) -> Vec<u8> {
        let (input, offset, count) = match message {
            Query::Start(_) => return Vec::new(),
            Query::Read(input, off, len) => (input, off, len),
            Query::Hash(input) => {
                let mut result = vec![0; 64];
                self.open(&input).read(&mut result);
                return result;
            }
        };
        let prev = self.cursor.take();
        let (mut reader, mut skip) = match prev
            .and_then(|c| kernel::skip(c.input == input, c.position, offset).map(|n| (c.reader, n)))
        {
            Some(pair) => pair,
            None => (self.open(&input), offset),
        };
        let mut discard = [0; 1024];
        while skip > 0 {
            let chunk = skip.min(discard.len());
            reader.read(&mut discard[..chunk]);
            skip -= chunk;
        }
        let mut result = vec![0; count];
        reader.read(&mut result);
        if let Some(position) = offset.checked_add(count) {
            self.cursor.replace(Some(Cursor {
                input,
                position,
                reader,
            }));
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kernel::{Next, Oracle, Program};
    use std::cell::Cell;

    struct Count(usize);

    impl Program<(), ()> for Count {
        fn next(self) -> Next<Self, ()> {
            if self.0 == 0 {
                Next::Finished(true)
            } else {
                Next::Ask(self, ())
            }
        }
        fn resume(self, _: ()) -> Self {
            Count(self.0 - 1)
        }
    }
    struct Counter(Cell<usize>);

    impl Oracle<(), ()> for Counter {
        fn answer(&self, _: ()) {
            self.0.set(self.0.get() + 1);
        }
    }

    #[test]
    fn group_hash_calls() {
        // Use unique replies to distinguish cache hits from recomputation.
        struct Calls(Cell<u8>);

        impl kernel::ForkOracle for Calls {
            fn read64(&self, input: &[u8]) -> [u8; 64] {
                let ordinal = self.0.get() + 1;
                self.0.set(ordinal);
                let lift = matches!(ordinal, 1..=16 | 30..=54);
                assert_eq!(input.len(), if lift { 183 } else { 179 });
                [ordinal; 64]
            }

            fn start(&self, _: &[u8]) {
                panic!("group commitments use fixed digests")
            }
        }

        let oracle = Calls(Cell::new(0));
        let ctx = groups::Contexts {
            lift: [1; 64],
            plain: [2; 64],
        };
        let key = groups::key(&oracle, &ctx, [3; 64], [4; 64]).unwrap();
        assert_eq!(oracle.0.get(), 29);
        assert_eq!(key.blind, std::array::from_fn(|i| [1 + i as u8; 64]));
        assert_eq!(key.switch, std::array::from_fn(|i| [17 + i as u8; 64]));
        let job = groups::job(&oracle, &ctx, [5; 64], [6; 64], [7; 64], [8; 64]).unwrap();
        assert_eq!(oracle.0.get() - 29, 50);
        assert_eq!(job.plan, std::array::from_fn(|i| [30 + i as u8; 64]));
        assert_eq!(job.rotation[..16], job.plan[..16]);
        assert_eq!(job.rotation[16..], [[53; 64], [54; 64]]);
        assert_eq!(job.switching, std::array::from_fn(|i| [55 + i as u8; 64]));
    }

    #[test]
    fn exact_timeout() {
        for (fuel, need, ok, left) in [
            (0, 0, true, 0),
            (0, 1, false, 0),
            (7, 6, true, 1),
            (7, 7, true, 0),
            (7, 8, false, 0),
        ] {
            let oracle = Counter(Cell::new(0));
            assert_eq!(kernel::interpret(&oracle, Count(need), fuel), (ok, left));
            assert_eq!(oracle.0.get() as u64, fuel - left);
        }
    }

    #[test]
    fn shared_ranges() {
        let oracle = Online::new(Domain::Online(5, [9; 32]).shake());
        let msg = vec![1, 2, 3];
        let all = oracle.answer(Query::Read(msg.clone(), 0, 2081));
        assert_eq!(oracle.answer(Query::Hash(msg.clone())), all[..64]);
        assert_eq!(
            oracle.answer(Query::Read(msg.clone(), 2049, 32)),
            all[2049..]
        );
        assert!(oracle.answer(Query::Start(msg.clone())).is_empty());
        assert_eq!(oracle.answer(Query::Read(msg.clone(), 11, 17)), all[11..28]);
        assert_eq!(oracle.answer(Query::Read(msg.clone(), 28, 7)), all[28..35]);
        assert_eq!(oracle.answer(Query::Read(msg.clone(), 47, 9)), all[47..56]);
        assert_ne!(oracle.answer(Query::Read(vec![4], 56, 11)), all[56..67]);
        assert_eq!(oracle.answer(Query::Read(msg, 67, 11)), all[67..78]);
    }
}
