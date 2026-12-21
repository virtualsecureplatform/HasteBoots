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

impl<H: Sponge> super::PrefixState for H {
    fn reset_to(&mut self, domain: &Self) {
        *self = domain.snapshot();
    }

    fn extend(&mut self, bytes: &[u8]) {
        self.push(bytes);
    }
}

/// Reuse an exact request prefix only when the caller has storage
/// for the new request. A failed reservation leaves the cache intact.
pub(crate) fn cached<H: Sponge>(
    domain: &H,
    cache: &mut super::PrefixCache<H>,
    pending: &[u8],
    tag: &[u8; 34],
    available: bool,
) -> Stream<H> {
    if !available {
        return domain.open(pending, tag);
    }
    super::cache_request(domain, cache, pending);
    from_request(domain, cache.saved.snapshot(), tag)
}

#[cfg(test)]
mod tests {
    use super::{ChallengeOracle, Domain, ForkOracle, LiveXof, cached, framed, from_request, raw};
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
    fn production_shake_callbacks_match_independent_vectors() {
        use crate::v13::kernel::control::Oracle;

        // Generated with Python hashlib.shake_256 over the message alone
        // and over the explicit online domain prefix followed by the message.
        let message: [u8; 137] = std::array::from_fn(|i| i as u8);
        let salt = std::array::from_fn(|i| i as u8);
        let mut raw_output = [0; 32];
        crate::v13::RawShake.prefix(&message, &mut raw_output);
        assert_eq!(
            raw_output,
            [
                0x01, 0xd9, 0x09, 0x52, 0xc6, 0x42, 0xa5, 0xeb, 0x2a, 0x8f, 0xc9, 0xd7, 0x13, 0xf8,
                0x43, 0xa4, 0x5d, 0x7a, 0xc0, 0x51, 0x32, 0xdd, 0xdc, 0xb2, 0xef, 0xc9, 0xbe, 0xbc,
                0x27, 0xe3, 0x7b, 0xcb,
            ]
        );
        let online = Domain::Online(0x8877665544332211, salt).shake();
        assert_eq!(
            online.read64(&message),
            [
                0x56, 0xc0, 0x57, 0xad, 0x5f, 0x0f, 0x0d, 0x33, 0x9c, 0xc4, 0xfc, 0xc5, 0xa6, 0x9b,
                0x2b, 0x4d, 0x17, 0x75, 0xef, 0x3c, 0xfa, 0x8c, 0xba, 0x47, 0x08, 0xb2, 0x3a, 0xdd,
                0x95, 0x9b, 0x14, 0xcf, 0xe2, 0x76, 0x29, 0x20, 0x43, 0xc1, 0xa1, 0x80, 0x0d, 0xf3,
                0x41, 0xc6, 0x05, 0x41, 0xf1, 0xc4, 0xf9, 0x39, 0x6e, 0x8b, 0x50, 0x2a, 0x70, 0xd0,
                0xeb, 0x66, 0x70, 0x79, 0xde, 0x39, 0x0c, 0xca,
            ]
        );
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

    #[test]
    fn cache_hits_resets_and_reservation_failures_match_fresh_requests() {
        let domain = Domain::Online(777, [101; 32]).shake();
        let mut cache = super::super::PrefixCache {
            saved: domain.clone(),
            input: Vec::new(),
            reused: 0,
            blocks: 0,
            compared: 0,
        };
        let mut previous = Vec::new();
        let (mut reused, mut blocks, mut compared) = (0, 0, 0);
        for (byte, size, available) in [
            (8, 94, true),
            (8, 136, true),
            (6, 100, false),
            (8, 136, true),
            (2, 141, true),
            (2, 304, true),
            (7, 813, false),
            (2, 1, true),
            (0, 0, true),
            (5, 2, false),
        ] {
            let msg = vec![byte; size];
            let tag = [byte + 2; 34];
            let mut fresh = domain.open(&msg, &tag);
            let mut actual = cached(&domain, &mut cache, &msg, &tag, available);
            if available {
                if previous.len() <= msg.len() {
                    compared += previous.len();
                }
                if msg.starts_with(&previous) {
                    reused += previous.len();
                    blocks += (42 + previous.len()) / 136;
                }
                previous = msg;
            }
            assert_eq!(cache.input, previous);
            assert_eq!(cache.reused, reused);
            assert_eq!(cache.blocks, blocks);
            assert_eq!(cache.compared, compared);
            for _ in 0..36 {
                let next = domain.trial(&mut fresh);
                assert_eq!(domain.trial(&mut actual), next);
                domain.absorb(&mut fresh, &next);
                domain.absorb(&mut actual, &next);
            }
            assert_eq!(domain.digest(actual), domain.digest(fresh));
        }
    }
}
