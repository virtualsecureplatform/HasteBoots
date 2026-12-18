use pcs::v13::{Backend, Command, Domain, Response, Service};
use rand::{SeedableRng, rngs::StdRng};
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};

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
