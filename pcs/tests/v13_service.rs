use pcs::v13::{Backend, Command, Domain, Response, Service};
use rand::{SeedableRng, rngs::StdRng};
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};

#[path = "v13_service/registered_batch.rs"]
mod registered_batch;

const VERIFY: u128 = 110_580_000_000_001;
type Packet = [u8; 64];

fn digest(mut hash: Shake256, msg: &[u8]) -> Packet {
    hash.update(msg);
    let mut out = [0; 64];
    hash.finalize_xof().read(&mut out);
    out
}

struct Fixture;

impl Backend<u8, Packet, (u8, Packet)> for Fixture {
    fn packet(&self, domain: Domain, pair: &u8) -> Packet {
        digest(domain.shake(), &[*pair])
    }

    fn matches_pair(&self, pair: &u8, q: &(u8, Packet)) -> bool {
        *pair == q.0
    }

    fn verify(&self, domain: Domain, pair: &u8, pkt: &Packet, q: &(u8, Packet)) -> bool {
        assert_eq!(*pair, q.0);
        digest(domain.shake(), pkt) == q.1
    }
}

fn fixture(balance: u128) -> Service<Fixture, StdRng, u8, Packet> {
    Service::new(Fixture, StdRng::seed_from_u64(115), 2, balance)
}

#[test]
fn framing() {
    let salt = std::array::from_fn(|i| i as u8);
    let slot = 0x0807060504030201;
    let mut raw = vec![1, 1, 2, 3, 4, 5, 6, 7, 8];
    raw.extend(salt);
    raw.extend([0, 255]);
    assert_eq!(
        digest(Domain::Setup(slot, salt).shake(), &[255]),
        digest(Shake256::default(), &raw)
    );
    raw[41] = 1;
    assert_eq!(
        digest(Domain::Online(slot, salt).shake(), &[255]),
        digest(Shake256::default(), &raw)
    );
    assert_eq!(
        digest(Domain::Key.shake(), &[255]),
        digest(Shake256::default(), &[0, 255])
    );
}

#[test]
fn switch_and_replay() {
    let mut svc = fixture(5 * VERIFY + 8);
    let mut proofs = [[0; 64]; 2];
    for (i, proof) in proofs.iter_mut().enumerate() {
        let Some(Response::Issued(s, packet)) = svc.execute(i, Command::Register(7)) else {
            panic!()
        };
        let pkt = *packet;
        assert_eq!(pkt, digest(Domain::Setup(i as u64, s).shake(), &[7]));
        *proof = digest(Domain::Online(i as u64, s).shake(), &pkt);
        if i == 0 {
            let mut raw = vec![1];
            raw.extend(0u64.to_le_bytes());
            raw.extend(s);
            raw.push(1);
            raw.extend(pkt);
            let mut answer = [0; 64];
            svc.read(&raw, &mut answer).unwrap();
            assert_eq!(answer, *proof);
        }
    }
    assert!(matches!(
        svc.execute(0, Command::Register(8)),
        Some(Response::Invalid)
    ));
    for (i, p, proof, ok) in [
        (0, 7, 0, true),
        (1, 7, 1, true),
        (0, 8, 0, false),
        (1, 7, 0, false),
        (0, 7, 0, true),
    ] {
        assert!(
            matches!(svc.execute(i,Command::Submit((p,proofs[proof]))),Some(Response::Decision(v)) if v==ok)
        );
    }
    assert_eq!(svc.remaining(), 0);
    assert!(svc.read(&[], &mut []).is_none());
}

#[test]
fn paid_public_resources() {
    // A new registration, a duplicate, a submission to an empty slot
    // and one to the existing slot all count, even on a negative reply.
    let mut svc = fixture(2 * VERIFY + 14);
    let _ = svc.execute(0, Command::Register(1)).unwrap();
    let _ = svc.execute(0, Command::Register(1)).unwrap();
    for i in [1, 0] {
        let _ = svc.execute(i, Command::Submit((0, [0; 64]))).unwrap();
    }
    for (input, output) in [(0, 0), (135, 136), (136, 0), (136, 137), (272, 272)] {
        svc.read(&vec![42; input], &mut vec![0; output]).unwrap();
    }
    assert_eq!(svc.remaining(), 0);
    assert!(svc.read(&[1; 136], &mut [0; 1]).is_none());
    assert!(svc.execute(0, Command::Register(2)).is_none());
    let w = svc.work();
    assert_eq!((w.reads, w.registrations, w.installations), (5, 2, 1));
    assert_eq!((w.submissions, w.encoded, w.eligible), (2, 0, 0));
    assert_eq!((w.raw_input.high, w.raw_input.low), (0, 679));
    assert_eq!((w.raw_output.high, w.raw_output.low), (0, 545));
    assert_eq!((w.raw_blocks.high, w.raw_blocks.low), (0, 11));
    let cost = svc.remote_work();
    assert_eq!((cost.requests, cost.prepaid), (9, 2 * VERIFY + 14));
    assert_eq!(
        (cost.total_high, cost.total_low),
        (0, 9 + cost.prepaid + 679 + 545)
    );

    let mut out = fixture(u128::MAX);
    assert!(out.execute(2, Command::Register(0)).is_none());
    assert!(out.read(&[], &mut []).is_none());
    let rejected = out.remote_work();
    assert_eq!((rejected.requests, rejected.prepaid), (0, 0));
    assert_eq!((rejected.total_high, rejected.total_low), (0, 0));
    assert_eq!(
        (
            out.work().reads,
            out.work().registrations,
            out.work().submissions
        ),
        (0, 0, 0)
    );
}

#[test]
fn salt_draws_follow_only_paid_first_registrations() {
    use std::cell::Cell;
    use std::rc::Rc;

    struct Source(Rc<Cell<u8>>);
    impl rand::CryptoRng for Source {}
    impl rand::RngCore for Source {
        fn next_u32(&mut self) -> u32 {
            unreachable!()
        }
        fn next_u64(&mut self) -> u64 {
            unreachable!()
        }
        fn fill_bytes(&mut self, salt: &mut [u8]) {
            assert_eq!(salt.len(), 32);
            let i = self.0.get() + 1;
            self.0.set(i);
            salt.fill(i);
        }
    }

    let count = Rc::new(Cell::new(0));
    let mut svc = Service::new(Fixture, Source(count.clone()), 3, VERIFY + 6);
    assert!(matches!(
        svc.execute(1, Command::Submit((0, [0; 64]))),
        Some(Response::Invalid)
    ));
    assert_eq!(count.get(), 0);
    for (i, expected) in [(2, 1), (0, 2)] {
        let Some(Response::Issued(salt, _)) = svc.execute(i, Command::Register(2)) else {
            panic!("fresh registration");
        };
        assert_eq!(salt, [expected; 32]);
    }
    assert!(matches!(
        svc.execute(0, Command::Register(2)),
        Some(Response::Invalid)
    ));
    assert!(svc.execute(1, Command::Register(2)).is_none());
    assert_eq!(count.get(), 2);
    assert_eq!((svc.work().installations, svc.work().registrations), (2, 3));

    let mut svc = Service::new(Fixture, Source(count.clone()), 1, u128::MAX);
    assert!(svc.execute(usize::MAX, Command::Register(1)).is_none());
    assert!(svc.execute(0, Command::Register(1)).is_none());
    let mut out = [7; 64];
    assert!(svc.read(&[0; 32], &mut out).is_none());
    assert_eq!(out, [7; 64]);
    assert_eq!(count.get(), 2);
    assert_eq!(svc.remaining(), u128::MAX);
    assert_eq!(svc.work().reads, 0);
    assert_eq!(svc.work().registrations, 0);
}

#[test]
fn admission() {
    let mut svc = fixture(2 * VERIFY - 1);
    assert!(matches!(
        svc.execute(0, Command::Submit((0, [0; 64]))),
        Some(Response::Invalid)
    ));
    assert_eq!(svc.remaining(), VERIFY - 1);
    assert!(svc.execute(0, Command::Submit((0, [0; 64]))).is_none());
    assert!(svc.execute(0, Command::Register(7)).is_none());
    assert_eq!(svc.remaining(), VERIFY - 1);
    let mut svc = fixture(u128::MAX);
    assert!(svc.execute(2, Command::Register(0)).is_none());
    assert_eq!(svc.remaining(), u128::MAX);
    let mut svc = fixture(1);
    assert!(svc.execute(0, Command::Register(0)).is_none());
    assert_eq!(svc.remaining(), 1);
}

use pcs::utils::hash::Digest512;
use pcs::v13::native::{
    ClaimedOutput, Contexts, Packet as Public, Pair, PlanRequest, Registered, RegisteredRequest,
    SessionRoots, Submission, Tables,
};

struct InputsOnly;

struct TestProgram(bool);
impl pcs::v13::Program<pcs::v13::native::Query, Vec<u8>> for TestProgram {
    fn next(self) -> pcs::v13::Next<Self, pcs::v13::native::Query> {
        if self.0 {
            pcs::v13::Next::Finished(true)
        } else {
            pcs::v13::Next::Ask(self, pcs::v13::native::Query::Hash(vec![9]))
        }
    }
    fn resume(self, bytes: Vec<u8>) -> Self {
        assert_eq!(bytes.len(), 64);
        Self(true)
    }
}

impl Tables<PlanRequest<u8>> for InputsOnly {
    type Verifier = TestProgram;
    fn roots(&self, setup: &Shake256, _: &Pair) -> SessionRoots {
        SessionRoots {
            witness: Digest512(digest(setup.clone(), b"witness")),
            flags: Digest512(digest(setup.clone(), b"flags")),
            coefficients: Digest512(digest(setup.clone(), b"coef")),
            borrows: Digest512(digest(setup.clone(), b"borrow")),
        }
    }

    fn program(&self, p: &Pair, _: &Public, payload: &PlanRequest<u8>) -> TestProgram {
        assert_eq!(p.words()[1457], 17);
        assert_eq!(payload.proof.design, 1);
        assert_eq!(payload.proof.fields.body.proof.last.nonce, 251);
        assert_eq!(payload.output.words()[0], 19);
        assert_eq!(payload.output.words()[728], 23);
        TestProgram(false)
    }
}

fn bound(
    h: Shake256,
    lift: bool,
    ctx: Digest512,
    tree: Digest512,
    index: u32,
    count: u32,
) -> Digest512 {
    let tag: &[u8] = if lift {
        b"HasteBoots LiftWHIR group bound root v2"
    } else {
        b"HasteBoots WHIR group bound root v1"
    };
    let bytes = bincode::serde::encode_to_vec(
        (tag, ctx, tree, index, count),
        bincode::config::standard().with_fixed_int_encoding(),
    )
    .unwrap();
    Digest512(digest(h, &bytes))
}

#[test]
fn registered_output_words() {
    const P: u64 = 18_446_744_069_414_584_321;
    let mut words = [P - 1; 729];
    words[728] = 42;
    let request = RegisteredRequest {
        output: ClaimedOutput::new(words).unwrap(),
        proof: (),
    };
    assert_eq!(request.output.words(), &words);
    for i in 0..words.len() {
        let mut bad = words;
        bad[i] = P;
        assert!(ClaimedOutput::new(bad).is_none());
        bad[i] = u64::MAX;
        assert!(ClaimedOutput::new(bad).is_none());
    }
}

#[test]
fn registered_groups_and_canonical_inputs() {
    let mut words = [0; 1458];
    for i in [0, 727, 728, 729, 1456, 1457] {
        words[i] = 18_446_744_069_414_584_321;
        assert!(Pair::new(words).is_none());
        words[i] -= 1;
        assert!(Pair::new(words).is_some());
        words[i] = 0;
    }
    let request = |proof| {
        let mut output = [0; 729];
        output[0] = 19;
        output[728] = 23;
        let mut fields = vec![0; 5682];
        // The final nonce precedes two empty opening vectors.
        fields[5658..5666].copy_from_slice(&251u64.to_le_bytes());
        PlanRequest::from_plan(output, proof, &fields).unwrap()
    };
    words[1457] = 17;
    let pair = Pair::new(words).unwrap();
    let setup = Contexts {
        lift: Digest512([3; 64]),
        plain: Digest512([4; 64]),
    };
    let blind = Digest512([1; 64]);
    let switch = Digest512([2; 64]);
    let server = Registered::new(InputsOnly, setup, blind, switch);
    let mut svc = Service::new(server, StdRng::seed_from_u64(99), 1, 2 + VERIFY * 7);
    let Some(Response::Issued(s, packet)) = svc.execute(0, Command::Register(pair.clone())) else {
        panic!()
    };
    let h = Domain::Setup(0, s).shake();
    let r = InputsOnly.roots(&h, &pair);
    for i in 0..16 {
        assert_eq!(
            packet.blind[i],
            bound(Domain::Key.shake(), true, setup.lift, blind, i as u32, 16)
        );
    }
    for i in 0..13 {
        assert_eq!(
            packet.switch[i],
            bound(
                Domain::Key.shake(),
                false,
                setup.plain,
                switch,
                i as u32,
                13
            )
        );
    }
    for i in 0..23 {
        assert_eq!(
            packet.plan[i],
            bound(h.clone(), true, setup.lift, r.witness, i as u32, 23)
        );
    }
    assert_eq!(packet.rotation[..16], packet.plan[..16]);
    for i in 16..18 {
        assert_eq!(
            packet.rotation[i],
            bound(h.clone(), true, setup.lift, r.flags, i as u32 - 16, 2)
        );
    }
    for i in 0..25 {
        let (root, slot, count) = if i < 13 {
            (r.coefficients, i, 15)
        } else {
            (r.borrows, i - 13, 12)
        };
        assert_eq!(
            packet.switching[i],
            bound(h.clone(), false, setup.plain, root, slot as u32, count)
        );
    }
    for i in [0, 727, 728, 729, 1456, 1457] {
        let mut bad = words;
        bad[i] ^= 1;
        let q = Submission {
            inputs: Pair::new(bad).unwrap(),
            payload: request(0),
        };
        assert!(matches!(
            svc.execute(0, Command::Submit(q)),
            Some(Response::Decision(false))
        ));
    }
    let q = Submission {
        inputs: pair,
        payload: request(1),
    };
    assert!(matches!(
        svc.execute(0, Command::Submit(q)),
        Some(Response::Decision(true))
    ));
    assert_eq!(svc.remaining(), 0);
}

#[test]
fn registered_multiplicity_body() {
    use pcs::v13::body::{Body, flag};

    // Independent fixture, including noncanonical transcript representatives.
    let mut bytes = vec![0; 3514];
    bytes[..8].copy_from_slice(&u64::MAX.to_le_bytes());
    bytes[2240..2242].copy_from_slice(&0x8002u16.to_le_bytes());
    bytes[3513] = 0xab;
    let mut counts = Vec::new();
    let mut vector = |bytes: &mut Vec<u8>, len: u64, size: usize, value: u8| {
        counts.push(bytes.len());
        bytes.extend_from_slice(&len.to_le_bytes());
        bytes.resize(bytes.len() + size * len as usize, value);
    };
    for row in 0..4 {
        vector(&mut bytes, 2, 32, row);
    }
    vector(&mut bytes, 2, 128, 4);
    vector(&mut bytes, 2, 0, 0);
    vector(&mut bytes, 1, 64, 5);
    vector(&mut bytes, 0, 64, 6);
    vector(&mut bytes, 3, 64, 7);
    for stage in 0..2 {
        vector(&mut bytes, 2, 256, stage + 8);
        vector(&mut bytes, 1, 64, stage + 10);
    }
    bytes.extend_from_slice(&[12; 64 * 32]);
    bytes.extend_from_slice(&123u64.to_le_bytes());
    vector(&mut bytes, 2, 64, 13);
    vector(&mut bytes, 3, 64, 14);
    let b = Body::from_bytes(&bytes).unwrap();
    assert_eq!(b.gates.y[0], u64::MAX);
    assert_eq!(b.proof.terminal[2][3], 0xab << 56);
    assert!(flag(b.flags, 3, 3) && flag(b.flags, 0, 1));
    assert!(!flag(b.flags, 1, 0) && !flag(b.flags, usize::MAX, 1));
    assert_eq!(b.proof.first_path.paths[0][0], [5; 64]);
    assert!(b.proof.first_path.paths[1].is_empty());
    assert_eq!(
        b.proof.third_path.blocks[1][7][3],
        u64::from_le_bytes([9; 8])
    );
    assert_eq!(b.proof.last.nonce, 123);
    assert_eq!(b.encoded_len(), bytes.len());
    assert_eq!(b.to_bytes(), bytes);
    for pos in counts {
        let mut invalid = bytes.clone();
        invalid[pos..pos + 8].fill(255);
        assert!(Body::from_bytes(&invalid).is_none());
    }
    assert!(Body::from_bytes(&bytes[..bytes.len() - 1]).is_none());
    bytes.push(0);
    assert!(Body::from_bytes(&bytes).is_none());
    let empty = vec![0; 5674];
    assert_eq!(Body::from_bytes(&empty).unwrap().to_bytes(), empty);
    assert!(Body::from_bytes(&empty[..5673]).is_none());
}

#[test]
fn registered_commitment_fields() {
    use pcs::v13::body::Fields;
    let mut frames = Vec::new();
    for kind in [0u8, 8] {
        frames.push(kind);
        frames.extend_from_slice(&2u64.to_le_bytes());
        frames.extend_from_slice(b"ab");
        frames.extend_from_slice(&1u64.to_le_bytes());
        frames.push(kind);
    }
    let encode = |data: &[u8]| {
        let mut bytes = (data.len() as u64).to_le_bytes().to_vec();
        bytes.extend_from_slice(data);
        bytes.resize(bytes.len() + 5674, 0);
        bytes
    };
    let bytes = encode(&frames);
    let mut fields = Fields::from_bytes(&bytes).unwrap();
    assert_eq!(fields.encoded_len(), bytes.len());
    assert_eq!(fields.prefix, frames);
    assert_eq!(fields.to_bytes().unwrap(), bytes);
    fields.prefix[20] = 9;
    assert!(fields.to_bytes().is_none());
    assert!(Fields::from_bytes(&encode(&fields.prefix)).is_none());
    for len in 0..frames.len() {
        assert_eq!(
            Fields::from_bytes(&encode(&frames[..len])).is_some(),
            len % 20 == 0
        );
    }
    for pos in [0, 9, 19, 29, 39] {
        let mut bad = bytes.clone();
        bad[pos..pos + 8].fill(255);
        assert!(Fields::from_bytes(&bad).is_none());
    }
}

#[test]
fn lean_auxiliary_batch() {
    use pcs::v13::body::Body;
    // Generated by FormalProof4FHE's V13BatchFixture.lean, not the Rust writer.
    let bytes = include_bytes!("data/v13_batch.bin");
    let roots = std::array::from_fn(|i| std::array::from_fn(|j| (i + j + 1) as u8));
    let b = Body::from_batch_bytes(bytes, &roots, 0xa55a).unwrap();
    assert_eq!(b.flags, 0xa55a);
    assert_eq!(b.gates.y, [u64::MAX, 0, 1, 2]);
    assert_eq!(b.gates.polys[10][3], [176, 177, 178, 179]);
    assert_eq!(b.cross[11][3], 267);
    assert_eq!(b.groups[3].count, u32::MAX);
    assert_eq!(b.proof.initial.nonce, 250);
    assert_eq!(b.proof.second.nonce, 251);
    assert_eq!(b.proof.third.nonce, 65536);
    assert_eq!(b.proof.last.nonce, 1 << 32);
    assert_eq!(b.proof.first_path.rows[3][0][0], 112);
    assert_eq!(b.proof.first_path.masks[0][15], 65);
    assert_eq!(b.proof.second_path.blocks[0][7][3], 241);
    assert_eq!(b.proof.third_path.blocks[0][7][3], 341);
    assert_eq!(b.proof.last.opening.blocks[0][1][2], 646);
    assert_eq!(b.proof.terminal[2][3], 361);
    assert_eq!(b.batch_bytes(&roots), bytes);
    let mut invalid = bytes.to_vec();
    invalid.push(0);
    assert!(Body::from_batch_bytes(&invalid, &roots, 0).is_none());
    assert!(Body::from_batch_bytes(&bytes[..bytes.len() - 1], &roots, 0).is_none());
    assert!(Body::from_batch_bytes(bytes, &[[0; 64]; 2], 0).is_none());
    for replacement in [&[251, 4, 0][..], &[3], &[254], &[255]] {
        let mut bad = bytes.to_vec();
        bad.splice(128..129, replacement.iter().copied());
        assert!(Body::from_batch_bytes(&bad, &roots, 0).is_none());
    }
}

#[test]
fn canonical_lookup_replay() {
    use pcs::v13::replay;
    assert!(replay::read(&[]).is_none());
    assert_eq!(replay::encoded_len(usize::MAX), None);
    for n in [0usize, 1, 65535, 65536, 65537, 131072, 131073] {
        let data: Vec<_> = (0..n).map(|i| (i % 251) as u8).collect();
        let mut prefix = vec![42];
        replay::append(&mut prefix, &data).unwrap();
        assert_eq!(prefix[0], 42);
        let wire = &prefix[1..];
        assert_eq!(wire.len(), n + 45 * n.div_ceil(65536).max(1));
        assert_eq!(Some(wire.len()), replay::encoded_len(n));
        assert!(replay::read(wire).unwrap().flatten().eq(data.iter()));
        assert!(replay::read(&wire[..wire.len() - 1]).is_none());
        for pos in [0, 1, 9, 37, 44] {
            let mut bad = wire.to_vec();
            bad[pos] ^= 1;
            assert!(replay::read(&bad).is_none());
        }
        replay::append(&mut prefix, &[]).unwrap();
        assert!(replay::read(&prefix[1..]).is_none());
    }
}

#[test]
fn adaptive_lookup_record() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{Collector, ReplayStep, append};
    struct Trace(usize, usize);
    impl Collector<usize, Vec<u8>, u8> for Trace {
        fn step(self) -> ReplayStep<Self, usize, u8> {
            match self.0 {
                0 => ReplayStep::Need(self, 0),
                1 => ReplayStep::Need(self, 1),
                2 => {
                    let n = self.1;
                    ReplayStep::Need(self, n)
                }
                3 => ReplayStep::Need(self, 64),
                _ => ReplayStep::Done(self.1 as u8),
            }
        }
        fn resume(self, bytes: Vec<u8>) -> Self {
            match self.0 {
                0 => {
                    assert!(bytes.is_empty());
                    Trace(1, 0)
                }
                1 => Trace(2, 65_000 + bytes[0] as usize),
                2 => {
                    assert_eq!(bytes, vec![7; self.1]);
                    Trace(3, 0)
                }
                _ => {
                    assert_eq!(bytes, [9; 64]);
                    Trace(4, bytes[63] as usize)
                }
            }
        }
    }
    let public = [0; 17];
    let roots = [[1u8; 64], [2; 64], [3; 64], [4; 64]];
    let mut data = roots.concat();
    data.push(250);
    data.extend(vec![7; 65_250]);
    data.extend([9; 64]); // Digest straddles the frame boundary.
    let run = |bytes: &[u8], header: &[u8], budget| {
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        fields.prefix = public.to_vec();
        append(&mut fields.prefix, bytes).unwrap();
        fields.read_back(header, budget, |r| {
            assert_eq!(r, &roots);
            Trace(0, 0)
        })
    };
    assert_eq!(run(&data, &public, 4), (Some((roots, 9)), 0));
    assert_eq!(run(&data, &public, 8), (Some((roots, 9)), 4));
    assert_eq!(run(&data, &public, 3), (None, 0));
    assert_eq!(run(&data, &[1; 17], 8), (None, 8));
    assert_eq!(run(&data[..255], &public, 8), (None, 8));
    assert_eq!(run(&data[..data.len() - 1], &public, 8), (None, 4));
    data.push(0);
    assert_eq!(run(&data, &public, 8), (None, 4));
}

#[test]
fn replay_work_on_rejection() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{Collector, ReplayStep, append, replay_limit};
    struct One(Option<usize>);
    impl Collector<usize, Vec<u8>, ()> for One {
        fn step(self) -> ReplayStep<Self, usize, ()> {
            match self.0 {
                Some(n) => ReplayStep::Need(self, n),
                None => ReplayStep::Done(()),
            }
        }

        fn resume(self, bytes: Vec<u8>) -> Self {
            assert_eq!(self.0, Some(bytes.len()));
            assert!(bytes.iter().enumerate().all(|(i, b)| *b == (i % 251) as u8));
            One(None)
        }
    }
    let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
    let mut payload = vec![0; 256];
    let n = 3 * 65536 + 19;
    payload.extend((0..n).map(|i| (i % 251) as u8));
    append(&mut fields.prefix, &payload).unwrap();
    let cap = replay_limit();
    assert_eq!(cap, 1 << 45);
    let run = |budget, width| fields.read_back(&[], budget, |_| One(Some(width)));
    assert_eq!(run(cap, n), (Some(([[0; 64]; 4], ())), cap - 1));
    assert_eq!(run(0, n), (None, 0));
    assert_eq!(run(cap, usize::MAX), (None, cap - 1));
    assert_eq!(run(cap, n - 1), (None, cap - 1));
    fields.prefix[0] = 0;
    assert_eq!(
        fields.read_back::<(), One>(&[], cap, |_| panic!("invalid framing reached collector")),
        (None, cap)
    );
}

#[test]
fn replay_cursor_boundaries() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{Collector, ReplayStep, append};
    struct Reads<'a>(&'a [usize], usize);
    impl Collector<usize, Vec<u8>, usize> for Reads<'_> {
        fn step(self) -> ReplayStep<Self, usize, usize> {
            match self.0.first().copied() {
                Some(n) => ReplayStep::Need(self, n),
                None => ReplayStep::Done(self.1),
            }
        }
        fn resume(self, bytes: Vec<u8>) -> Self {
            assert_eq!(bytes.len(), self.0[0]);
            for (i, b) in bytes.iter().enumerate() {
                assert_eq!(*b, ((self.1 + i) % 251) as u8);
            }
            Self(&self.0[1..], self.1 + bytes.len())
        }
    }
    for widths in [
        &[0, 0][..],
        &[65536 - 256, 0],
        &[65536 - 256, 0, 1, 65535, 0, 65536, 1],
        &[65535 - 256, 2, 131072, 65535, 0],
    ] {
        let n = widths.iter().sum::<usize>();
        let mut data = vec![0; 256];
        data.extend((0..n).map(|i| (i % 251) as u8));
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        append(&mut fields.prefix, &data).unwrap();
        assert_eq!(
            fields.read_back(&[], widths.len() as u64, |_| Reads(widths, 0)),
            (Some(([[0; 64]; 4], n)), 0)
        );
    }
}

#[test]
fn replay_checks_every_header_byte() {
    use pcs::v13::replay::{append, read};
    let mut wire = Vec::new();
    append(&mut wire, &vec![3; 2 * 65536 + 7]).unwrap();
    let stride = 65536 + 45;
    for start in [0, stride, 2 * stride] {
        for pos in start..start + 45 {
            assert!(read(&wire[..=pos]).is_none());
            wire[pos] ^= 1;
            assert!(read(&wire).is_none());
            wire[pos] ^= 1;
        }
        wire[start + 45] ^= 1;
        assert!(read(&wire).is_some());
    }
    assert_eq!(
        read(&wire).unwrap().map(<[u8]>::len).collect::<Vec<_>>(),
        [65536, 65536, 7]
    );
    let mut short = Vec::new();
    append(&mut short, &[1; 8]).unwrap();
    append(&mut short, &[2; 8]).unwrap();
    assert!(read(&short).is_none());
}

#[test]
fn replay_binds_complete_public_prefix_and_preserves_root_order() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{Collector, ReplayStep, append};

    struct Done;
    impl Collector<usize, Vec<u8>, ()> for Done {
        fn step(self) -> ReplayStep<Self, usize, ()> {
            ReplayStep::Done(())
        }
        fn resume(self, _: Vec<u8>) -> Self {
            panic!("empty record requested a response")
        }
    }
    let mut public = Vec::new();
    for kind in [0, 1, 8] {
        public.push(kind);
        public.extend_from_slice(&1u64.to_le_bytes());
        public.push(kind);
        public.extend_from_slice(&3u64.to_le_bytes());
        public.extend_from_slice(&[0, 255, kind]);
    }
    let roots: [[u8; 64]; 4] = std::array::from_fn(|i| std::array::from_fn(|j| (64 * i + j) as u8));
    let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
    fields.prefix = public.clone();
    append(&mut fields.prefix, &roots.concat()).unwrap();
    let fields = Fields::from_bytes(&fields.to_bytes().unwrap()).unwrap();
    assert_eq!(
        fields.read_back(&public, 7, |r| {
            assert_eq!(r, &roots);
            Done
        }),
        (Some((roots, ())), 7)
    );
    let reject = |prefix: &[u8]| {
        assert_eq!(
            fields.read_back::<(), Done>(prefix, 7, |_| panic!("unexpected match")),
            (None, 7)
        );
    };
    for i in 0..public.len() {
        public[i] ^= 1;
        reject(&public);
        public[i] ^= 1;
        reject(&public[..i]);
    }
    reject(&fields.prefix);
    reject(&[0; 1024]);
}

#[test]
fn lean_registered_public_frames() {
    use pcs::utils::hash::Digest512;
    use pcs::v13::native::{ClaimedOutput, Packet, Pair};
    let roots = |i: usize| Digest512(std::array::from_fn(|j| (i + j) as u8));
    let packet = Packet {
        blind: std::array::from_fn(roots),
        switch: std::array::from_fn(|i| roots(32 + i)),
        plan: std::array::from_fn(|i| roots(64 + i)),
        rotation: [Digest512::default(); 18],
        switching: [Digest512::default(); 25],
    };
    let pair = Pair::new(std::array::from_fn(|i| i as u64)).unwrap();
    let output = ClaimedOutput::new(std::array::from_fn(|i| 1458 + i as u64)).unwrap();
    let mut acc = std::array::from_fn(|i| 3000 + i as u64);
    let actual = packet.public_frames(&pair, &output, &acc).unwrap();
    let expected = include_bytes!("data/v13_public.bin");
    assert_eq!(actual.len(), expected.len());
    assert_eq!(actual.iter().zip(expected).position(|(a, b)| a != b), None);
    use pcs::v13::replay::{Collector, ReplayStep, append, replay_limit};
    struct Read(bool);
    impl Collector<usize, Vec<u8>, u8> for Read {
        fn step(self) -> ReplayStep<Self, usize, u8> {
            if self.0 {
                ReplayStep::Done(7)
            } else {
                ReplayStep::Need(self, 1)
            }
        }
        fn resume(self, bytes: Vec<u8>) -> Self {
            assert_eq!(bytes, [7]);
            Self(true)
        }
    }
    let mut fields = pcs::v13::body::Fields::from_bytes(&[0; 5682]).unwrap();
    fields.prefix = actual;
    let mut data = vec![5; 256];
    data.push(7);
    append(&mut fields.prefix, &data).unwrap();
    let request = PlanRequest::from_plan(*output.words(), (), &fields.to_bytes().unwrap()).unwrap();
    assert_eq!(
        request.read_registered(&pair, &packet, &acc, |_| Read(false)),
        (Some(([[5; 64]; 4], 7)), replay_limit() - 1)
    );
    let reject = |pair: &Pair, packet: &Packet, acc: &[u64; 2048]| {
        assert_eq!(
            request
                .read_registered::<u8, Read>(pair, packet, acc, |_| panic!("unexpected binding")),
            (None, replay_limit())
        );
    };
    reject(&Pair::new([0; 1458]).unwrap(), &packet, &acc);
    acc[2047] += 1;
    reject(&pair, &packet, &acc);
    acc[2047] -= 1;
    let mut packet = packet;
    packet.plan[22].0[63] ^= 1;
    reject(&pair, &packet, &acc);
    acc[2047] = 18446744069414584321;
    assert!(packet.public_frames(&pair, &output, &acc).is_none());
}

#[test]
fn adaptive_phase_handoff() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{Collector, Phases, ReplayStep, Sampler, append};

    struct Phase(usize, Option<Vec<u8>>);
    impl Collector<usize, Vec<u8>, Vec<u8>> for Phase {
        fn step(self) -> ReplayStep<Self, usize, Vec<u8>> {
            match self.1 {
                Some(log) => ReplayStep::Done(log),
                None => {
                    let width = self.0;
                    ReplayStep::Need(self, width)
                }
            }
        }
        fn resume(self, bytes: Vec<u8>) -> Self {
            assert_eq!(bytes.len(), self.0);
            Self(0, Some(bytes))
        }
    }

    struct Build;
    impl Sampler<Vec<u8>, Phase> for Build {
        fn start(self, log: &Vec<u8>) -> Phase {
            match log.first() {
                Some(&255) => Phase(0, Some(vec![])),
                Some(&n) => Phase(usize::from(n), None),
                None => Phase(1, None),
            }
        }
    }

    let run = |input: &[u8], first, budget| {
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        let mut payload = vec![0; 256];
        payload.extend_from_slice(input);
        append(&mut fields.prefix, &payload).unwrap();
        let (out, left) = fields.read_back(&[], budget, |_| {
            Phases::<_, _, Vec<u8>, Phase>::Producer(first, Build)
        });
        (out.map(|(_, logs)| logs), left)
    };
    let one = || Phase(1, None);
    assert_eq!(run(&[2, 8, 9], one(), 2), (Some((vec![2], vec![8, 9])), 0));
    assert_eq!(run(&[2, 8, 9], one(), 1), (None, 0));
    assert_eq!(run(&[2, 8], one(), 4), (None, 2));
    assert_eq!(run(&[1, 8, 9], one(), 4), (None, 2));
    assert_eq!(run(&[0], one(), 2), (Some((vec![0], vec![])), 0));
    assert_eq!(run(&[255], one(), 1), (Some((vec![255], vec![])), 0));
    assert_eq!(
        run(&[7], Phase(0, Some(vec![])), 1),
        (Some((vec![], vec![7])), 0)
    );
    assert_eq!(
        run(&[], Phase(0, Some(vec![255])), 0),
        (Some((vec![255], vec![])), 0)
    );
}

#[test]
fn monitored_replay_preserves_queries_and_replies() {
    use pcs::v13::body::Fields;
    use pcs::v13::native::Query;
    use pcs::v13::replay::{
        Collector, Entry, Monitor, PhaseLog, PhaseMachine, Phases, ReplayStep, Sampler, append,
    };

    struct Script(u8, usize);
    impl PhaseMachine for Script {
        fn next(self) -> Option<(Self, Query)> {
            let msg = vec![17, 33];
            let q = match self.0 {
                0 => Query::Start(msg),
                1 => Query::Read(msg, 9, 0),
                2 => Query::Hash(msg),
                3 | 4 => Query::Read(msg, 9, self.1),
                _ => return None,
            };
            Some((self, q))
        }
        fn resume(self, answer: &[u8]) -> Self {
            let width = match self.0 {
                0 | 1 => {
                    assert!(answer.is_empty());
                    0
                }
                2 => {
                    assert_eq!(answer.len(), 64);
                    answer[0] as usize
                }
                _ => {
                    assert_eq!(answer.len(), self.1);
                    self.1
                }
            };
            Script(self.0 + 1, width)
        }
    }

    let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
    let mut bytes = vec![0; 256];
    bytes.extend([2; 64]);
    bytes.extend([11, 22, 33, 44]);
    append(&mut fields.prefix, &bytes).unwrap();
    let begin = || Monitor::Ready(Script(0, 0), Vec::<Entry>::new());
    let (result, remaining) = fields.read_back(&[], 5, |_| begin());
    let (_, log) = result.unwrap();
    assert_eq!(remaining, 0);
    assert_eq!(log.len(), 5);
    assert!(matches!(&log[0].0, Query::Start(x) if x == &[17,33]));
    assert!(matches!(&log[1].0, Query::Read(_, 9, 0)));
    assert!(matches!(&log[2].0, Query::Hash(_)));
    assert_eq!(log[2].1, [2; 64]);
    for i in [3, 4] {
        assert!(matches!(&log[i].0, Query::Read(x,9,2) if x == &[17,33]));
    }
    assert_eq!(log[3].1, [11, 22]);
    assert_eq!(log[4].1, [33, 44]);
    let (result, left) = fields.read_back(&[], 4, |_| begin());
    assert!(result.is_none());
    assert_eq!(left, 0);
    let ReplayStep::Need(pending, 0) = begin().step() else {
        panic!()
    };
    assert!(matches!(pending.resume(vec![1]).step(), ReplayStep::Reject));
    assert!(matches!(begin().resume(vec![]).step(), ReplayStep::Reject));

    type Recorded = Monitor<Script, Vec<Entry>>;
    struct Derive;
    impl Sampler<Vec<Entry>, Recorded> for Derive {
        fn start(self, producer: &Vec<Entry>) -> Recorded {
            let width = usize::from(producer[2].1[0]);
            Monitor::Ready(Script(3, width), Vec::new())
        }
    }
    let mut both = Fields::from_bytes(&[0; 5682]).unwrap();
    bytes.extend([55, 66, 77, 88]);
    append(&mut both.prefix, &bytes).unwrap();
    let run = |budget| {
        both.read_back(&[], budget, |_| {
            Phases::<_, _, Vec<Entry>, Recorded>::Producer(begin(), Derive)
        })
    };
    let (result, left) = run(9);
    let (_, (producer, sampler)) = result.unwrap();
    assert_eq!(left, 2);
    assert_eq!(producer.len(), 5);
    assert_eq!(producer[4].1, [33, 44]);
    assert_eq!(sampler.len(), 2);
    assert_eq!(sampler[0].1, [55, 66]);
    assert_eq!(sampler[1].1, [77, 88]);
    let (result, left) = run(6);
    assert!(result.is_none());
    assert_eq!(left, 0);

    struct Full;
    impl PhaseLog for Full {
        fn record(self, _: Query, _: Vec<u8>) -> Option<Self> {
            None
        }
    }
    let (out, left) = fields.read_back(&[], 8, |_| Monitor::Ready(Script(0, 0), Full));
    assert!(out.is_none());
    assert_eq!(left, 7);
}

#[test]
fn collection_debits_rejected_goldilocks_candidates() {
    use pcs::v13::body::Fields;
    use pcs::v13::native::Query;
    use pcs::v13::replay::{Entry, GoldReads, Monitor, append, gold_word};
    const Q: u64 = 18446744069414584321;
    assert_eq!(gold_word(&[0; 7]), None);
    assert_eq!(gold_word(&[0; 9]), None);
    for x in [0, 1, 0x0102030405060708, Q - 1, Q, u64::MAX] {
        assert_eq!(gold_word(&x.to_le_bytes()), (x < Q).then_some(x));
    }
    assert!(GoldReads::new(vec![], usize::MAX - 7, 1, 1).is_none());
    assert!(GoldReads::new(vec![], usize::MAX - 8, 1, 1).is_some());
    let run = |words: &[u64], remaining, fuel, budget| {
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        let mut record = vec![0; 256];
        for word in words {
            record.extend(word.to_le_bytes());
        }
        append(&mut fields.prefix, &record).unwrap();
        let machine = GoldReads::new(vec![9], 16, remaining, fuel).unwrap();
        let (result, left) = fields.read_back(&[], budget, |_| {
            Monitor::Ready(machine, Vec::<Entry>::new())
        });
        (result.map(|(_, log)| log), left)
    };
    let words = [Q, Q - 1, u64::MAX, 0];
    let (result, left) = run(&words, 2, 10, 7);
    assert_eq!(left, 3);
    let log = result.unwrap();
    assert_eq!(log.len(), words.len());
    for (i, (query, answer)) in log.iter().enumerate() {
        assert!(matches!(query, Query::Read(m, off, 8) if m == &[9] && *off == 16 + 8 * i));
        assert_eq!(*answer, words[i].to_le_bytes());
    }
    let (result, left) = run(&words, 2, 10, 3);
    assert!(result.is_none());
    assert_eq!(left, 0);
    assert_eq!(run(&words[..3], 2, 3, 4).0.unwrap().len(), 3);
    assert_eq!(run(&[], 2, 0, 4).0.unwrap().len(), 0);
    assert_eq!(run(&[], 0, 3, 4).0.unwrap().len(), 0);
}

#[test]
fn field_request_binds_every_trial_and_only_finishes_when_complete() {
    use pcs::v13::body::Fields;
    use pcs::v13::native::Query;
    use pcs::v13::replay::{Entry, GoldRequest, Monitor, append};
    const Q: u64 = 18446744069414584321;
    let label = b"x\0y";
    let run = |payload: &[u8], count, fuel, budget| {
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        let mut record = vec![0; 256];
        record.extend_from_slice(payload);
        append(&mut fields.prefix, &record).unwrap();
        let request = GoldRequest::new(vec![77, 99], label, count, fuel).unwrap();
        let (out, left) = fields.read_back(&[], budget, |_| {
            Monitor::Ready(request, Vec::<Entry>::new())
        });
        (out.map(|(_, log)| log), left)
    };
    let mut pending = vec![77, 99, 4];
    pending.extend(3u64.to_le_bytes());
    pending.extend(label);
    pending.extend(24u64.to_le_bytes());
    pending.extend(u128::from(Q).to_le_bytes());
    pending.extend(2u64.to_le_bytes());
    let mut bytes = Vec::new();
    for x in [Q, 42, u64::MAX, 0] {
        bytes.extend(x.to_le_bytes());
    }
    let mut receipt = b"HasteBoots consumed field bytes v1".to_vec();
    receipt.extend(&bytes);
    let (suspended, left) = run(&bytes[..24], 2, 3, 7);
    assert_eq!(left, 3);
    assert_eq!(suspended.unwrap().len(), 4);
    assert!(run(&bytes, 2, 4, 7).0.is_none());
    bytes.extend([23; 64]);
    let (out, left) = run(&bytes, 2, 4, 9);
    assert_eq!(left, 2);
    let log = out.unwrap();
    assert_eq!(log.len(), 7);
    assert!(matches!(&log[0].0, Query::Start(x) if *x == pending));
    for i in 0..4 {
        assert!(matches!(&log[i+1].0, Query::Read(x, off, 8) if *x == pending && *off == i*8));
    }
    assert!(matches!(&log[5].0, Query::Start(x) if *x == receipt));
    assert!(matches!(&log[6].0, Query::Read(x, 0, 64) if *x == receipt));
    assert_eq!(log[6].1, [23; 64]);
    assert!(run(&bytes, 2, 4, 6).0.is_none());
    assert!(run(&bytes, 2, 3, 7).0.is_none());
    assert_eq!(run(&[0; 64], 0, 0, 3).0.unwrap().len(), 3);
    assert_eq!(run(&[], 1, 0, 1).0.unwrap().len(), 1);
    assert!(GoldRequest::new(vec![], &[], 1, usize::MAX).is_none());
}

#[test]
fn registered_scalar_uses_four_words_and_the_binomial_basis() {
    use pcs::v13::body::Fields;
    use pcs::v13::native::Query;
    use pcs::v13::replay::{Entry, Monitor, append, scalar_replay, scalar_request};
    fn frame(out: &mut Vec<u8>, kind: u8, label: &[u8], payload: &[u8]) {
        out.push(kind);
        for item in [label, payload] {
            out.extend((item.len() as u64).to_le_bytes());
            out.extend(item);
        }
    }
    let mut basis = 4u64.to_le_bytes().to_vec();
    for i in 0..4 {
        for j in 0..4 {
            for k in 0..4 {
                let coefficient: u128 = match (i + j == k, i + j == k + 4) {
                    (true, _) => 1,
                    (_, true) => 7,
                    _ => 0,
                };
                basis.extend(coefficient.to_le_bytes());
            }
        }
    }
    let mut expected = vec![17, 18];
    frame(&mut expected, 1, b"typed request kind", b"scalar");
    frame(
        &mut expected,
        1,
        b"field challenge kind",
        b"extension vector",
    );
    frame(&mut expected, 1, b"extension basis", &basis);
    let mut request = 18446744069414584321u128.to_le_bytes().to_vec();
    request.extend(4u64.to_le_bytes());
    frame(&mut expected, 4, b"alpha", &request);

    let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
    let mut payload = vec![0; 256];
    payload.extend([255; 8]);
    let words = [0, 0x0123456789abcdefu64, 18446744069414584320, 7];
    for word in words {
        payload.extend(word.to_le_bytes());
    }
    payload.extend([1; 64]);
    append(&mut fields.prefix, &payload).unwrap();
    let machine = scalar_request(vec![17, 18], b"alpha", 5).unwrap();
    let (out, left) = fields.read_back(&[], 8, |_| Monitor::Ready(machine, Vec::<Entry>::new()));
    let (_, log) = out.unwrap();
    assert_eq!(left, 0);
    assert_eq!(log.len(), 8);
    assert!(matches!(&log[0].0, Query::Start(msg) if msg == &expected));
    assert!(matches!(&log[5].0, Query::Read(msg, 32, 8) if msg == &expected));
    assert!(matches!(&log[7].0, Query::Read(msg, 0, 64) if msg.ends_with(&payload[256..296])));

    let collect = |fields: &Fields, fuel, budget| {
        fields.read_back(&[], budget, |_| {
            scalar_replay(vec![17, 18], b"alpha".to_vec(), fuel).unwrap()
        })
    };
    let (out, left) = collect(&fields, 5, 9);
    let value = out.unwrap().1.unwrap();
    assert_eq!(left, 1);
    assert_eq!(value.words, words);
    let mut receipt = 40u128.to_le_bytes().to_vec();
    receipt.extend([1; 64]);
    frame(&mut expected, 5, b"alpha", &receipt);
    assert_eq!(value.input, expected);

    let (out, left) = collect(&fields, 5, 7);
    assert!(out.is_none());
    assert_eq!(left, 0);
    assert!(collect(&fields, 4, 9).0.is_none());
    let mut partial = Fields::from_bytes(&[0; 5682]).unwrap();
    append(&mut partial.prefix, &payload[..288]).unwrap();
    let (out, left) = collect(&partial, 4, 9);
    assert!(out.unwrap().1.is_none());
    assert_eq!(left, 4);
    let mut short = Fields::from_bytes(&[0; 5682]).unwrap();
    append(&mut short.prefix, &payload[..359]).unwrap();
    let (out, left) = collect(&short, 5, 9);
    assert!(out.is_none());
    assert_eq!(left, 1);
    assert!(scalar_replay(vec![], vec![], usize::MAX).is_none());
}

#[test]
fn row_folds_share_transcript_and_budget() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{append, row_folds, scalar_replay};
    fn record(bytes: &[u8]) -> Fields {
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        let mut payload = vec![0; 256];
        payload.extend(bytes);
        append(&mut fields.prefix, &payload).unwrap();
        fields
    }
    let initial = vec![17, 18];
    let run = |bytes: &[u8], count, fuel, budget| {
        record(bytes).read_back(&[], budget, |_| {
            row_folds(initial.clone(), count, fuel).unwrap()
        })
    };
    let (out, left) = run(&[], 0, 0, 9);
    assert_eq!(left, 9);
    assert_eq!(out.unwrap().1.unwrap(), (initial.clone(), vec![]));
    let mut pre = initial.clone();
    let mut all = Vec::new();
    let mut expected = Vec::new();
    for i in 0..3u64 {
        let mut bytes = Vec::new();
        if i != 1 {
            bytes.extend(u64::MAX.to_le_bytes());
        }
        let words = [i, 10 + i, 20 + i, 30 + i];
        for word in words {
            bytes.extend(word.to_le_bytes());
        }
        bytes.extend([i as u8 + 1; 64]);
        let label = b"LiftWHIR multi-root row fold r".to_vec();
        let (out, _) = record(&bytes).read_back(&[], 8, |_| scalar_replay(pre, label, 5).unwrap());
        pre = out.unwrap().1.unwrap().input;
        expected.push(words.to_vec());
        all.extend(bytes);
    }
    let (out, left) = run(&all, 3, 5, 25);
    assert_eq!(left, 2);
    assert_eq!(pre.len(), 2 + 3 * 1356);
    assert_eq!(out.unwrap().1.unwrap(), (pre, expected));
    assert!(run(&all, 3, 5, 22).0.is_none());
    assert!(run(&all, 2, 5, 25).0.is_none());
    assert!(run(&all[..all.len() - 1], 3, 5, 25).0.is_none());
    let mut suspended = all[..104].to_vec();
    suspended.extend([255; 40]);
    let (out, left) = run(&suspended, 3, 5, 25);
    assert!(out.unwrap().1.is_none());
    assert_eq!(left, 11);
    assert!(row_folds(vec![], usize::MAX, 5).is_none());
    assert!(row_folds(vec![], 3, usize::MAX).is_none());
}

#[test]
fn stage_chain_matches_individual_draws_and_suspends_on_short_fuel() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{append, scalar_chain, scalar_replay, stage_plan};
    fn record(bytes: &[u8]) -> Fields {
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        let mut payload = vec![0; 256];
        payload.extend(bytes);
        append(&mut fields.prefix, &payload).unwrap();
        fields
    }
    let run = |bytes: &[u8], count, budget| {
        let plan = stage_plan(&[1, 0], &[0], vec![5, 6], vec![7], count);
        record(bytes).read_back(&[], budget, |_| scalar_chain(vec![1], 5, plan))
    };
    fn frame(label: &[u8], payload: &[u8]) -> Vec<u8> {
        let mut bytes = vec![1];
        for part in [label, payload] {
            bytes.extend((part.len() as u64).to_le_bytes());
            bytes.extend(part);
        }
        bytes
    }
    for count in [0, 1, 3] {
        let mut input = vec![1];
        let mut expected = Vec::new();
        let mut payload = Vec::new();
        let mut draws = vec![
            (
                frame(b"LiftWHIR deferred row evals v1", &[1, 0]),
                "WHIR deferred batch gamma v1",
            ),
            (
                frame(b"LiftWHIR deferred cross evals v1", &[0]),
                "LiftWHIR deferred stage beta v1",
            ),
        ];
        for j in 0..count {
            draws.push((
                if j == 0 { vec![5, 6] } else { vec![] },
                "LiftWHIR multi-root row fold r",
            ));
        }
        draws.push((
            if count == 0 { vec![5, 6, 7] } else { vec![7] },
            "LiftWHIR DEEP batch gamma",
        ));
        draws.push((vec![], "LiftWHIR DEEP batch gamma round 2"));
        for (i, (extra, label)) in draws.into_iter().enumerate() {
            input.extend(extra);
            let mut bytes = [255; 8].to_vec();
            bytes.extend([i as u8; 32]);
            bytes.extend([i as u8 + 10; 64]);
            let draw = scalar_replay(input, label.as_bytes().to_vec(), 5).unwrap();
            let (out, _) = record(&bytes).read_back(&[], 8, |_| draw);
            let value = out.unwrap().1.unwrap();
            input = value.input;
            expected.push(value.words);
            payload.extend(bytes);
        }
        let cost = 8 * (count as u64 + 4);
        let (out, left) = run(&payload, count, cost + 1);
        assert_eq!(left, 1);
        assert_eq!(input.len(), 7 + 96 + 5418 + 1356 * count);
        assert_eq!(out.unwrap().1.unwrap(), (input, expected));
        assert!(run(&payload, count, cost - 1).0.is_none());
        assert!(run(&payload[..payload.len() - 1], count, cost).0.is_none());
        let mut suspended = payload[..104].to_vec();
        suspended.extend([255; 40]);
        let (out, left) = run(&suspended, count, 19);
        assert!(out.unwrap().1.is_none());
        assert_eq!(left, 5);
    }
}

#[test]
fn adaptive_draw_plan_uses_prior_coordinates() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{DrawPlan, append, scalar_chain};
    struct Plan;
    impl DrawPlan for Plan {
        fn next(self, words: &[Vec<u64>]) -> Option<(Self, Vec<u8>, Vec<u8>)> {
            match words.len() {
                0 => Some((self, vec![], vec![42])),
                1 if words[0][0] != 0 => Some((self, words[0][0].to_le_bytes().to_vec(), vec![43])),
                _ => None,
            }
        }
    }
    for bit in [0u8, 1] {
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        let mut bytes = vec![0; 256 + 96 * (1 + usize::from(bit))];
        bytes[256] = bit;
        append(&mut fields.prefix, &bytes).unwrap();
        let (out, left) = fields.read_back(&[], 14, |_| scalar_chain(vec![], 4, Plan));
        let (post, rows) = out.unwrap().1.unwrap();
        assert_eq!(rows.len(), 1 + usize::from(bit));
        assert_eq!(left, if bit == 0 { 7 } else { 0 });
        if bit == 1 {
            assert_eq!(&post[1298..1306], &1u64.to_le_bytes());
        }
    }
}

#[test]
fn stage_vectors_preserve_boundaries_and_quartic_order() {
    use pcs::v13::replay::{StagePlan, StageWrite, typed_stage_plan};
    for (n, prefix) in [
        (0, vec![0]),
        (250, vec![250]),
        (251, vec![251, 251, 0]),
        (65535, vec![251, 255, 255]),
        (65536, vec![252, 0, 0, 1, 0]),
    ] {
        let encoded = vec![7u64; n].write_stage(vec![42]);
        assert_eq!(encoded.len(), 1 + prefix.len() + 8 * n);
        assert_eq!(encoded[0], 42);
        assert_eq!(encoded[1..1 + prefix.len()], prefix);
        assert!(
            encoded[1 + prefix.len()..]
                .chunks_exact(8)
                .all(|w| w == 7u64.to_le_bytes())
        );
    }
    let rows = vec![vec![vec![vec![1, 2]], vec![vec![]]], vec![]];
    let crosses = vec![vec![], vec![[0, 1, 2, u64::MAX]]];
    let StagePlan::Gamma(row, cross, _, _, 2) =
        typed_stage_plan(&rows, &crosses, vec![], vec![], 2)
    else {
        panic!("expected gamma first");
    };
    let mut expected = vec![2, 2, 1, 2];
    expected.extend(1u64.to_le_bytes());
    expected.extend(2u64.to_le_bytes());
    expected.extend([1, 0, 0]);
    assert_eq!(row[47..], expected);
    let mut expected = vec![2, 0, 1, 4];
    for word in [0, 1, 2, u64::MAX] {
        expected.extend(word.to_le_bytes());
    }
    assert_eq!(cross[49..], expected);
}

#[test]
fn native_stages_match_typed_frames_and_replay_at_exact_budget() {
    use pcs::v13::body::Fields;
    use pcs::v13::replay::{
        StagePlan, append, rotation_stage, scalar_chain, switching_stage, typed_stage_plan,
    };
    fn check<const N: usize>(build: fn(&[u64; N]) -> StagePlan, frame_size: usize) {
        let words = std::array::from_fn(|i| (i as u64).wrapping_mul(0x123456789abcdef));
        let rows = vec![vec![vec![words.to_vec()]]];
        let folds = N / 4;
        let expected = typed_stage_plan(&rows, &vec![], vec![], vec![], folds);
        let parts = |p| match p {
            StagePlan::Gamma(r, c, m, s, n) => (r, c, m, s, n),
            _ => panic!("expected gamma"),
        };
        let actual = parts(build(&words));
        assert_eq!(actual.0.len() + actual.1.len(), frame_size);
        assert_eq!(actual, parts(expected));
        let draws = folds + 4;
        let mut fields = Fields::from_bytes(&[0; 5682]).unwrap();
        append(&mut fields.prefix, &vec![0; 256 + 96 * draws]).unwrap();
        let run = |b| fields.read_back(&[], b, |_| scalar_chain(vec![], 4, build(&words)));
        let cost = 7 * draws as u64;
        let (out, left) = run(cost);
        assert_eq!(left, 0);
        let (bytes, challenges) = out.unwrap().1.unwrap();
        assert_eq!(bytes.len(), frame_size + 5418 + 1356 * folds);
        assert_eq!(challenges, vec![vec![0; 4]; draws]);
        assert!(run(cost - 1).0.is_none());
    }
    check(rotation_stage, 6055);
    check(switching_stage, 901);
}

#[test]
fn native_masking_matches_wide_arithmetic_in_both_banks() {
    use pcs::v13::replay::{
        StagePlan, masked_rotation_stage, masked_switching_stage, rotation_stage, switching_stage,
    };
    fn check<const N: usize>(
        masked: fn([u64; N], &[u64; N]) -> StagePlan,
        plain: fn(&[u64; N]) -> StagePlan,
    ) {
        const P: u64 = 18446744069414584321;
        let edges = [0, 1, 2, P - 2, P - 1, P, P + 1, u64::MAX];
        let folded = std::array::from_fn(|i| edges[i % 8]);
        let pads = std::array::from_fn(|i| edges[(i / 8) % 8]);
        let expected =
            std::array::from_fn(|i| ((folded[i] as u128 + pads[i] as u128) % P as u128) as u64);
        let parts = |p| match p {
            StagePlan::Gamma(r, c, m, s, n) => (r, c, m, s, n),
            _ => panic!("expected gamma"),
        };
        assert_eq!(parts(masked(folded, &pads)), parts(plain(&expected)));
    }
    check(masked_rotation_stage, rotation_stage);
    check(masked_switching_stage, switching_stage);
}

#[test]
fn native_folds_match_packed_evaluation() {
    use algebra::matrix_weighted::{Matrix, MatrixPair, PackedTable};
    use algebra::{Field, Goldilocks as F};
    use pcs::v13::fold::{Cell, Weights, evaluate};
    use rand::RngCore;
    let mut rng = StdRng::seed_from_u64(396);
    let mut word = || rng.next_u64();
    let pairs: Vec<Weights> = (0..16)
        .map(|_| std::array::from_fn(|_| std::array::from_fn(|_| std::array::from_fn(|_| word()))))
        .collect();
    let matrix =
        |m: &[Cell; 4]| Matrix::new(4, m.iter().flatten().copied().map(F::new).collect()).unwrap();
    let query: Vec<_> = pairs
        .iter()
        .map(|p| MatrixPair {
            zero: matrix(&p[0]),
            one: matrix(&p[1]),
        })
        .collect();
    let check = |mut cells: Vec<Cell>, d: usize| {
        let input: Vec<_> = cells.iter().flatten().copied().map(F::new).collect();
        let expected = PackedTable::evaluate_slice(d, 4, &input, &query[..d]).unwrap();
        let got = evaluate(&mut cells, &pairs[..d]).unwrap();
        assert_eq!(got.map(F::new).as_slice(), expected.as_slice());
        assert_eq!(got, cells[0]);
    };
    for d in [0, 1, 2, 9, 10, 16] {
        let cells: Vec<_> = (0..1 << d)
            .map(|_| std::array::from_fn(|_| word()))
            .collect();
        check(cells, d);
    }
    let mut padded = vec![[0; 4]; 1024];
    padded[7] = [1, u64::MAX, 0, 5];
    check(padded.clone(), 10);
    padded[519] = padded[7];
    check(padded, 10);
    check(vec![[0, 1, u64::MAX, 7]; 1024], 10);
    assert_eq!(evaluate(&mut [], &[]), None);
    assert_eq!(evaluate(&mut [[0; 4]; 3], &pairs[..1]), None);
    assert_eq!(evaluate(&mut [[0; 4]; 2], &[[[[0; 4]; 4]; 2]; 17]), None);
}

#[test]
fn native_banks_fold_mask_and_pack_in_row_order() {
    use pcs::v13::replay::{
        StagePlan, rotation_from_rows, rotation_stage, switching_from_rows, switching_stage,
    };
    let mut pair = [[[0; 4]; 4]; 2];
    for lane in 0..4 {
        pair[0][lane][lane] = 2;
        pair[1][lane][(lane + 1) % 4] = 3;
    }
    let row = |i: usize| vec![[i as u64; 4], [1, 2, 3, 4]];
    let word = |j: usize| (2 * (j / 4) + 3 * ((j + 1) % 4 + 1) + j) as u64;
    let parts = |p| match p {
        StagePlan::Gamma(r, c, m, s, n) => (r, c, m, s, n),
        _ => panic!("expected gamma"),
    };
    let rotation = rotation_from_rows(
        std::array::from_fn(row),
        &[pair],
        &std::array::from_fn(|i| i as u64),
    );
    assert_eq!(
        parts(rotation.unwrap()),
        parts(rotation_stage(&std::array::from_fn(word)))
    );
    let switching = switching_from_rows(
        std::array::from_fn(row),
        &[pair],
        &std::array::from_fn(|i| i as u64),
    );
    assert_eq!(
        parts(switching.unwrap()),
        parts(switching_stage(&std::array::from_fn(word)))
    );
    let mut bad = std::array::from_fn(row);
    bad[24].pop();
    assert!(switching_from_rows(bad, &[pair], &[0; 100]).is_none());
}

#[test]
fn veil_suffix_uses_complete_fold_history_at_first_deep_draw() {
    use pcs::v13::replay::{DrawPlan, StagePlan, VeilPlan, VeilSource, VeilWords};
    use std::cell::Cell;

    fn frame(label: &[u8], values: &[[u64; 4]], vector: bool) -> Vec<u8> {
        let mut payload = Vec::new();
        if vector {
            payload.push(228);
        }
        for value in values {
            payload.push(4);
            for word in value {
                payload.extend(word.to_le_bytes());
            }
        }
        let mut out = vec![1];
        out.extend((label.len() as u64).to_le_bytes());
        out.extend(label);
        out.extend((payload.len() as u64).to_le_bytes());
        out.extend(payload);
        out
    }
    struct Source<'a>(&'a Cell<usize>, usize);
    impl VeilSource for Source<'_> {
        fn finish(&self, draws: &[Vec<u64>]) -> VeilWords {
            self.0.set(self.0.get() + 1);
            assert_eq!(draws.len(), self.1 + 2);
            for (i, draw) in draws.iter().enumerate() {
                assert_eq!(draw, &[i as u64, 1, 2, 3]);
            }
            let otp = draws.last().unwrap().as_slice().try_into().unwrap();
            let tail = (0..228).map(|i| [i, 3, 5, draws[1][0]]).collect();
            VeilWords::new(otp, tail).unwrap()
        }
    }
    for n in [0, 1, 25, 186] {
        let calls = Cell::new(0);
        let start = |suffix| StagePlan::Gamma(vec![2], vec![3], vec![4], suffix, n);
        assert!(VeilPlan::new(start(vec![1]), Source(&calls, n)).is_none());
        assert!(VeilPlan::new(StagePlan::Second, Source(&calls, n)).is_none());
        let mut plan = VeilPlan::new(start(vec![]), Source(&calls, n)).unwrap();
        let mut draws = Vec::new();
        for j in 0..n + 4 {
            let (next, extra, _) = plan.next(&draws).unwrap();
            assert_eq!(calls.get(), usize::from(j >= n + 2));
            let mut expected = match j {
                0 => vec![2],
                1 => vec![3],
                2 => vec![4],
                _ => vec![],
            };
            if j == n + 2 {
                let mut bytes = frame(
                    b"LiftWHIR VEIL ZK blinded y_eval_otp v1",
                    &[[n as u64 + 1, 1, 2, 3]],
                    false,
                );
                let tail: Vec<_> = (0..228).map(|i| [i, 3, 5, 1]).collect();
                bytes.extend(frame(b"LiftWHIR VEIL ZK combined tail v1", &tail, true));
                assert_eq!(bytes.len(), 7663);
                expected.extend(bytes);
            }
            assert_eq!(extra, expected);
            draws.push(vec![j as u64, 1, 2, 3]);
            plan = next;
        }
        assert!(plan.next(&draws).is_none());
        assert_eq!(calls.get(), 1);
    }
    for n in [0, 227, 229] {
        assert!(VeilWords::new([0; 4], vec![[0; 4]; n]).is_none());
    }
}

#[test]
fn veil_sampling_stops_on_the_sixth_rejection_in_each_buffer() {
    use pcs::v13::veil::VeilJob;

    // Test-only source. Six rejected words start at the selected sample.
    struct Tape {
        cursor: u64,
        reject_at: u64,
    }
    impl rand::CryptoRng for Tape {}
    impl rand::RngCore for Tape {
        fn next_u32(&mut self) -> u32 {
            unreachable!()
        }
        fn fill_bytes(&mut self, _: &mut [u8]) {
            unreachable!()
        }
        fn next_u64(&mut self) -> u64 {
            let i = self.cursor;
            self.cursor += 1;
            if (self.reject_at..self.reject_at + 6).contains(&i) {
                u64::MAX
            } else {
                i
            }
        }
    }

    for reject_at in [32767, 33679, 34591, 40291] {
        let mut tape = Tape {
            cursor: 0,
            reject_at,
        };
        assert!(VeilJob::sample(&mut tape).is_none());
        assert_eq!(tape.cursor, reject_at + 6);
    }
    let mut tape = Tape {
        cursor: 0,
        reject_at: 40292,
    };
    let job = VeilJob::sample(&mut tape).unwrap();
    let all = job
        .auxiliary
        .iter()
        .chain(job.rotation.iter())
        .chain(job.switching.iter())
        .chain(job.rows.iter())
        .copied();
    assert!(all.eq(0..40292));
    assert_eq!(tape.cursor, 40292);
}

#[test]
fn lookup_batch_matches_individual_field_divisions() {
    use algebra::{AbstractExtensionField, Field, Goldilocks as F, GoldilocksExtension4 as K};
    use pcs::v13::fold::{Cell, LookupTerm, lookup_weights};
    use rand::RngCore;
    let mut rng = StdRng::seed_from_u64(117);
    let mut cell = || std::array::from_fn(|_| rng.next_u64());
    let decode = |x: Cell| K::from_base_fn(|i| F::new(x[i]));
    let mut terms = Vec::new();
    let mut expected = [[0; 4]; 255];
    for i in 0..767 {
        let position = i % expected.len();
        let factor = cell();
        let denominator = cell();
        terms.push(LookupTerm {
            position,
            factor,
            denominator,
        });
        let value = decode(expected[position]) + decode(factor) / decode(denominator);
        expected[position] = std::array::from_fn(|j| value.as_base_slice()[j].value());
    }
    let mut out = [[u64::MAX; 4]; 255];
    assert!(lookup_weights(&terms, &mut out));
    assert_eq!(out, expected);
    assert!(lookup_weights(&[], &mut out));
    assert_eq!(out, [[0; 4]; 255]);
    terms[51].position = 255;
    assert!(!lookup_weights(&terms, &mut out));
    terms[51].position = 51;
    for zero in [[0; 4], [0xffff_ffff_0000_0001; 4]] {
        terms[511].denominator = zero;
        assert!(!lookup_weights(&terms, &mut out));
    }
}

#[test]
fn lookup_groups_advance_across_empty_and_overlapping_tables() {
    use pcs::v13::fold::{LookupGroup, lookup_terms, lookup_weights};
    let word = |x| [x, 0, 0, 0];
    let groups = [
        LookupGroup::new(1, vec![word(1), word(2)]).unwrap(),
        LookupGroup::new(0, vec![]).unwrap(),
        LookupGroup::new(2, vec![word(4), word(1)]).unwrap(),
    ];
    let terms = lookup_terms(&groups, word(2));
    let actual: Vec<_> = terms
        .iter()
        .map(|t| (t.position, t.factor, t.denominator))
        .collect();
    assert_eq!(
        actual,
        [
            (1, word(2), word(1)),
            (2, word(2), word(2)),
            (2, word(8), word(4)),
            (3, word(8), word(1)),
        ]
    );
    let mut out = [word(99); 4];
    assert!(lookup_weights(&terms, &mut out));
    assert_eq!(out, [word(0), word(2), word(3), word(8)]);
    assert!(lookup_terms(&[], word(2)).is_empty());
    assert!(LookupGroup::new(usize::MAX, vec![word(1)]).is_none());
    assert!(LookupGroup::new(usize::MAX, vec![]).is_some());
}

#[test]
fn lookup_table_matches_forward_power_sums() {
    use algebra::{AbstractExtensionField, Field, Goldilocks as F, GoldilocksExtension4 as K};
    use pcs::v13::fold::{Cell, LookupGroup, lookup_terms, lookup_weights};
    use rand::RngCore;
    let mut rng = StdRng::seed_from_u64(771);
    let rows: Vec<Vec<u64>> = (0..33)
        .map(|n| (0..n).map(|_| rng.next_u64()).collect())
        .collect();
    let decode = |x: Cell| K::from_base_fn(|i| F::new(x[i]));
    let unit = [1, 0, 0, 0];
    let z = [u64::MAX, 7, 9, 4];
    for y in [[0; 4], unit, [9, 11, u64::MAX, 19]] {
        let group = LookupGroup::from_table(5, &rows, y, z).unwrap();
        let terms = lookup_terms(&[group], unit);
        assert_eq!(terms.len(), rows.len());
        for (i, row) in rows.iter().enumerate() {
            let mut acc = decode(z);
            let mut power = decode(unit);
            for &v in row {
                acc += power * decode([v, 0, 0, 0]);
                power *= decode(y);
            }
            assert_eq!(terms[i].position, 5 + i);
            assert_eq!(
                terms[i].denominator,
                std::array::from_fn(|j| acc.as_base_slice()[j].value())
            );
        }
    }
    assert!(LookupGroup::from_table(usize::MAX, &rows, unit, z).is_none());
    let bad = LookupGroup::from_table(0, &[vec![0xffff_ffff_0000_0000]], unit, unit).unwrap();
    let mut out = [z];
    assert!(!lookup_weights(&lookup_terms(&[bad], unit), &mut out));
    assert_eq!(out, [z]);
}

#[test]
fn lookup_shift_selection_stops_at_first_usable_draw() {
    use pcs::v13::fold::{LookupGroup, lookup_terms};
    let p = 0xffff_ffff_0000_0001_u64;
    let word = |x| [x, 0, 0, 0];
    let rows = [vec![p - 1], vec![], vec![0, p - 1]];
    let y = word(2);
    let draws = [[p; 4], word(1), word(2), word(p + 3), word(5)];
    for n in 0..4 {
        assert!(LookupGroup::select(7, &rows, y, &draws[..n]).is_none());
    }
    for n in 4..=5 {
        let (used, shift, group) = LookupGroup::select(7, &rows, y, &draws[..n]).unwrap();
        assert_eq!((used, shift), (4, word(3)));
        let terms = lookup_terms(&[group], word(1));
        assert_eq!(
            terms.iter().map(|t| t.denominator).collect::<Vec<_>>(),
            [word(2), word(3), word(1)]
        );
    }
    let (used, shift, _) = LookupGroup::select(0, &[], y, &draws).unwrap();
    assert_eq!((used, shift), (2, word(1)));
    assert!(LookupGroup::select(usize::MAX, &rows, y, &draws).is_none());
}
