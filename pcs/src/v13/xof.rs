//! Registered SHAKE framing, cached request streams and receipts.
//!
//! The digest implementation only has to initialize, copy, absorb,
//! finalize and squeeze. All byte ordering and state selection live here.
use super::{ChallengeOracle, Domain, ForkOracle, LiveXof, domain_prefix, merkle};

pub(crate) trait Sponge: Sized {
    type Reader;

    fn empty() -> Self;
    fn snapshot(&self) -> Self;
    fn push(&mut self, input: &[u8]);
    fn reader(self) -> Self::Reader;
    fn read(reader: &mut Self::Reader, out: &mut [u8]);
}

pub(crate) fn framed<H: Sponge>(domain: Domain) -> H {
    let (prefix, session) = domain_prefix(domain);
    let mut state = H::empty();
    state.push(&[prefix]);
    if let Some((index, salt, tag)) = session {
        state.push(&index);
        state.push(&salt);
        state.push(&[tag]);
    }
    state
}

pub(crate) fn raw<H: Sponge>(message: &[u8], output: &mut [u8]) {
    let mut state = H::empty();
    state.push(message);
    H::read(&mut state.reader(), output);
}

pub(crate) fn extend<H: Sponge>(domain: &H, input: &[u8]) -> H {
    let mut state = domain.snapshot();
    state.push(input);
    state
}

fn take<H: Sponge, const N: usize>(reader: &mut H::Reader) -> [u8; N] {
    let mut bytes = [0; N];
    H::read(reader, &mut bytes);
    bytes
}

pub(crate) fn digest<H: Sponge, const N: usize>(mut state: H, input: &[u8]) -> [u8; N] {
    state.push(input);
    take::<H, N>(&mut state.reader())
}

impl<H: Sponge> ChallengeOracle for H {
    fn bytes<const N: usize>(&self, input: &[u8]) -> [u8; N] {
        digest(self.snapshot(), input)
    }
}

impl<H: Sponge> ForkOracle for H {
    fn read64(&self, input: &[u8]) -> [u8; 64] {
        digest(self.snapshot(), input)
    }

    fn start(&self, input: &[u8]) {
        let _ = extend(self, input).reader();
    }
}

impl<H: Sponge> merkle::Prefix for H {
    fn absorb(&self, input: &[u8]) -> Self {
        extend(self, input)
    }
}

pub(crate) struct Stream<H: Sponge> {
    reader: H::Reader,
    receipt: H,
    pub(crate) receipt_len: usize,
}

/// The request may already have been absorbed by a prefix cache.
/// The receipt always starts from the original domain.
pub(crate) fn from_request<H: Sponge>(domain: &H, request: H, tag: &[u8; 34]) -> Stream<H> {
    Stream {
        reader: request.reader(),
        receipt: extend(domain, tag),
        receipt_len: tag.len(),
    }
}

impl<H: Sponge> LiveXof<Stream<H>> for H {
    fn open(&self, pending: &[u8], tag: &[u8; 34]) -> Stream<H> {
        from_request(self, extend(self, pending), tag)
    }

    fn trial(&self, state: &mut Stream<H>) -> [u8; 8] {
        take::<H, 8>(&mut state.reader)
    }

    fn absorb(&self, state: &mut Stream<H>, bytes: &[u8; 8]) {
        state.receipt.push(bytes);
        // This diagnostic length has no influence on the digest.
        state.receipt_len = state.receipt_len.saturating_add(bytes.len());
    }

    fn digest(&self, state: Stream<H>) -> [u8; 64] {
        take::<H, 64>(&mut state.receipt.reader())
    }
}

#[cfg(test)]
mod tests {
    use super::{ChallengeOracle, Domain, ForkOracle, LiveXof, framed, from_request, raw};
    use sha3::{
        Shake256,
        digest::{ExtendableOutput, Update, XofReader},
    };

    fn reference<const N: usize>(chunks: &[&[u8]]) -> [u8; N] {
        let mut state = Shake256::default();
        for chunk in chunks {
            state.update(chunk);
        }
        let mut result = [0; N];
        state.finalize_xof().read(&mut result);
        result
    }

    #[test]
    fn prefixes_and_raw_reads_match_one_contiguous_input() {
        let salt = std::array::from_fn(|i| (i * 7) as u8);
        let id: u64 = 0x8877665544332211;
        let mut setup = vec![1, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
        setup.extend_from_slice(&salt);
        let mut online = setup.clone();
        setup.push(0);
        online.push(1);
        for (d, prefix) in [
            (Domain::Key, vec![0]),
            (Domain::Setup(id, salt), setup),
            (Domain::Online(id, salt), online),
        ] {
            let domain = framed::<Shake256>(d);
            for len in [0, 93, 94, 95, 135, 136, 137, 1107] {
                let msg = vec![0xa9; len];
                let bytes = reference::<281>(&[&prefix, &msg]);
                assert_eq!(domain.bytes::<281>(&msg), bytes);
                assert_eq!(domain.read64(&msg), bytes[..64]);
                let mut raw_out = [0; 281];
                raw::<Shake256>(&[&prefix[..], &msg].concat(), &mut raw_out);
                assert_eq!(raw_out, bytes);
            }
        }
    }

    #[test]
    fn saved_request_and_receipt_have_independent_cursors() {
        let salt = [0xcd; 32];
        let domain = Domain::Online(u64::MAX, salt).shake();
        let msg = [0xab; 317];
        let tag = [0x7f; 34];
        let mut saved = domain.clone();
        saved.update(&msg[..136]);
        saved.update(&msg[136..]);
        let mut a = domain.open(&msg, &tag);
        let mut b = from_request(&domain, saved, &tag);
        let expected = reference::<320>(&[&[1], &[255; 8], &salt, &[1], &msg]);
        let mut receipt = tag.to_vec();
        for (i, block) in expected.chunks_exact(8).enumerate() {
            let word = domain.trial(&mut a);
            assert_eq!(word, block);
            assert_eq!(domain.trial(&mut b), word);
            if i % 5 != 0 {
                // Receipt updates follow the caller, independent of the XOF offset.
                let mut bytes = word;
                bytes[0] ^= 0x55;
                domain.absorb(&mut a, &bytes);
                domain.absorb(&mut b, &bytes);
                receipt.extend_from_slice(&bytes);
            }
        }
        assert_eq!(a.receipt_len, receipt.len());
        assert_eq!(b.receipt_len, receipt.len());
        let digest = reference::<64>(&[&[1], &[255; 8], &salt, &[1], &receipt]);
        assert_eq!(domain.digest(a), digest);
        assert_eq!(domain.digest(b), digest);
    }
}
