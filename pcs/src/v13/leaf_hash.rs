//! Registered base, mask and extension leaf hashes. The tag and context
//! are absorbed once per tree. Workers hash only a leaf's word encoding.
use super::{
    ForkOracle,
    body::Hash,
    groups::put,
    merkle::{self, Prefix},
};

pub(crate) fn base_seed<D: Prefix>(domain: &D) -> D {
    let (tag, ctx, round) = super::base_header();
    merkle::seed(domain, &tag, &ctx).absorb(&round)
}

pub(crate) fn mask_seed<D: Prefix>(domain: &D) -> D {
    let (tag, ctx) = super::mask_header();
    merkle::seed(domain, &tag, &ctx)
}

pub(crate) fn extension_seed<D: Prefix>(domain: &D, round: u8) -> D {
    let (tag, ctx, id) = super::extension_header(round);
    merkle::seed(domain, &tag, &ctx).absorb(&id)
}

#[inline]
fn write(buf: &mut [u8], mut pos: usize, words: &[[u8; 8]]) -> usize {
    let mut i = 0;
    while i < words.len() {
        pos = put(buf, pos, &words[i]);
        i += 1;
    }
    pos
}

#[inline]
pub(crate) fn base<D: ForkOracle>(state: &D, i: u64, block: &[u64; 4]) -> Hash {
    let mut buf = [0; 48];
    write(&mut buf, 0, &super::base_leaf(i, block));
    state.read64(&buf)
}

#[inline]
pub(crate) fn mask<D: ForkOracle>(state: &D, i: u64, block: &[u64; 16]) -> Hash {
    let mut buf = [0; 144];
    write(&mut buf, 0, &super::mask_leaf(i, block));
    state.read64(&buf)
}

/// The three registered extension widths are 8, 8 and 2. A word
/// contains a degree marker and four coefficients. Hash only the
/// bytes written, so the narrow final layer gets no trailing zeros.
#[inline]
pub(crate) fn extension<D: ForkOracle, const W: usize>(
    state: &D,
    i: u64,
    block: &[[u64; 4]; W],
) -> Hash {
    let mut buf = [0; 16 + 40 * 8];
    let (location, count) = super::leaf_words(i, W as u64);
    let mut pos = write(&mut buf, 0, &[location, count]);
    let mut j = 0;
    while j < W {
        pos = write(&mut buf, pos, &super::extension_word(&block[j]));
        j += 1;
    }
    state.read64(&buf[0..pos])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v13::kernel::Domain;
    use sha3::{
        Shake256,
        digest::{ExtendableOutput, Update, XofReader},
    };

    fn expected(tag: &[u8; 4], round: Option<u8>, index: u64, count: u64, data: &[u64]) -> Hash {
        let mut header = Vec::from(*tag);
        header.extend(super::super::base_header().1);
        if let Some(round) = round {
            header.extend((round as u32).to_le_bytes());
        }
        for x in [index, count].iter().chain(data) {
            header.extend(x.to_le_bytes());
        }
        let mut domain = Domain::Online(0x332211, [8; 32]).shake();
        domain.update(&header);
        let mut out = [0; 64];
        domain.finalize_xof().read(&mut out);
        out
    }

    fn check_extension<const W: usize>(domain: &Shake256, round: u8, i: u64) {
        let values = std::array::from_fn::<_, W, _>(|j| {
            std::array::from_fn(|l| i.wrapping_add((j * 17 + l) as u64))
        });
        let mut data = Vec::new();
        for x in values {
            data.push(4);
            data.extend(x);
        }
        assert_eq!(
            extension(&extension_seed(domain, round), i, &values),
            expected(b"WHE1", Some(round), i, W as u64, &data)
        );
    }

    #[test]
    fn all_registered_leaf_widths_match_contiguous_frames() {
        let domain = Domain::Online(0x332211, [8; 32]).shake();
        let base_prefix = base_seed(&domain);
        let mask_prefix = mask_seed(&domain);
        for i in [0u64, 1, 0xff03, 0x7766554433221100, u64::MAX] {
            let x = [0, 0x8899776655443322, u64::MAX, i];
            assert_eq!(
                base(&base_prefix, i, &x),
                expected(b"WHB1", Some(0), i, 4, &x)
            );
            let y = std::array::from_fn(|k| i.wrapping_add((k * 65537) as u64));
            assert_eq!(
                mask(&mask_prefix, i, &y),
                expected(b"WHG1", None, i, 16, &y)
            );
            check_extension::<8>(&domain, 1, i);
            check_extension::<8>(&domain, 2, i);
            check_extension::<2>(&domain, 3, i);
        }
    }
}
