//! Slice reader for the projected proof under bincode's standard configuration.
//! Keep the unconsumed suffix at every step. In particular a vector length
//! never controls a reservation before the corresponding bytes are available.

use super::{
    AbstractExtensionField, Digest512, E, F, Field, MerkleMultiProof, Opening, Proof, Round,
};

type Decoded<'a, T> = Option<(T, &'a [u8])>;

trait ReadProof: Sized {
    fn read(input: &[u8]) -> Decoded<'_, Self>;
}

fn count(input: &[u8]) -> Decoded<'_, usize> {
    let (&tag, rest) = input.split_first()?;
    if tag < 251 {
        return Some((usize::from(tag), rest));
    }
    match tag {
        251 => {
            let (buf, tail) = rest.split_first_chunk::<2>()?;
            Some((usize::from(u16::from_le_bytes(*buf)), tail))
        }
        252 => {
            let (buf, tail) = rest.split_first_chunk::<4>()?;
            Some((u32::from_le_bytes(*buf) as usize, tail))
        }
        253 => {
            let (buf, tail) = rest.split_first_chunk::<8>()?;
            Some((usize::try_from(u64::from_le_bytes(*buf)).ok()?, tail))
        }
        _ => None,
    }
}

impl ReadProof for F {
    fn read(input: &[u8]) -> Decoded<'_, Self> {
        let (buf, rest) = input.split_first_chunk::<8>()?;
        Some((F::new(u64::from_le_bytes(*buf)), rest))
    }
}

impl ReadProof for Digest512 {
    fn read(input: &[u8]) -> Decoded<'_, Self> {
        let (buf, rest) = input.split_first_chunk::<64>()?;
        Some((Digest512(*buf), rest))
    }
}

impl<T: ReadProof> ReadProof for Vec<T> {
    fn read(input: &[u8]) -> Decoded<'_, Self> {
        let (len, mut rest) = count(input)?;
        let mut out = Vec::new();
        for _ in 0..len {
            let (x, tail) = T::read(rest)?;
            out.push(x);
            rest = tail;
        }
        Some((out, rest))
    }
}

impl ReadProof for E {
    fn read(input: &[u8]) -> Decoded<'_, Self> {
        let (len, mut rest) = count(input)?;
        if len != 6 {
            return None;
        }
        let mut limbs = [F::new(0); 6];
        for i in 0..6 {
            let (x, tail) = F::read(rest)?;
            limbs[i] = x;
            rest = tail;
        }
        Some((E::from_base_slice(&limbs), rest))
    }
}

impl ReadProof for [E; 2] {
    fn read(input: &[u8]) -> Decoded<'_, Self> {
        let (left, rest) = E::read(input)?;
        let (right, tail) = E::read(rest)?;
        Some(([left, right], tail))
    }
}

impl ReadProof for Round {
    fn read(input: &[u8]) -> Decoded<'_, Self> {
        let (answers, rest) = Vec::read(input)?;
        let (polys, rest) = Vec::read(rest)?;
        let (symbols, rest) = Vec::read(rest)?;
        let (aux_hashes, tail) = Vec::read(rest)?;
        let path = MerkleMultiProof { aux_hashes };
        let opening = Opening { symbols, path };
        Some((
            Round {
                answers,
                polys,
                opening,
            },
            tail,
        ))
    }
}

pub(super) fn decode(input: &[u8]) -> Option<Proof> {
    let (roots, rest) = Vec::read(input)?;
    let (rounds, rest) = Vec::read(rest)?;
    let (final_table, tail) = Vec::read(rest)?;
    if !tail.is_empty() {
        return None;
    }
    Some(Proof {
        roots,
        rounds,
        final_table,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use bincode::{
        config::standard,
        serde::{decode_from_slice, encode_to_vec},
    };

    fn encode(proof: &Proof) -> Vec<u8> {
        encode_to_vec(proof, standard()).unwrap()
    }

    fn serde(input: &[u8]) -> Option<Proof> {
        let (value, used) = decode_from_slice(input, standard()).ok()?;
        (used == input.len()).then_some(value)
    }

    fn sample() -> Proof {
        let x = E::from_base_slice(&[
            F::new(0),
            F::new(1),
            F::new(F::MODULUS_VALUE - 1),
            F::new(F::MODULUS_VALUE),
            F::new(F::MODULUS_VALUE + 1),
            F::new(u64::MAX),
        ]);
        let y = E::from_base_slice(&[F::new(42); 6]);
        Proof {
            roots: vec![Digest512([0xa6; 64])],
            rounds: vec![Round {
                answers: vec![y, x],
                polys: vec![[x, y], [y, x]],
                opening: Opening {
                    symbols: vec![F::new(u64::MAX), F::new(7)],
                    path: MerkleMultiProof {
                        aux_hashes: vec![Digest512([0x75; 64])],
                    },
                },
            }],
            final_table: vec![x],
        }
    }

    #[test]
    fn matches_serde_and_preserves_lazy_words() {
        let bytes = encode(&sample());
        assert_eq!(encode(&decode(&bytes).unwrap()), bytes);
        assert_eq!(encode(&serde(&bytes).unwrap()), bytes);
        for end in 0..bytes.len() {
            assert!(decode(&bytes[..end]).is_none());
            assert!(serde(&bytes[..end]).is_none());
        }
        let mut trailing = bytes;
        trailing.push(0);
        assert!(decode(&trailing).is_none());
    }

    #[test]
    fn count_widths_and_nonminimal_prefixes() {
        for n in [0, 1, 6, 250, 251, 65535, 65536, u32::MAX as u64, u64::MAX] {
            let buf = encode_to_vec(n, standard()).unwrap();
            assert_eq!(
                count(&buf).map(|(k, tail)| (k as u64, tail)),
                usize::try_from(n).ok().map(|_| (n, &[][..]))
            );
            for end in 0..buf.len() {
                assert!(count(&buf[..end]).is_none());
            }
        }
        for (tag, width) in [(251, 2), (252, 4), (253, 8)] {
            let mut bytes = vec![tag];
            bytes.extend_from_slice(&0u64.to_le_bytes()[..width]);
            bytes.extend([0, 0]);
            assert_eq!(encode(&decode(&bytes).unwrap()), [0, 0, 0]);
            assert_eq!(encode(&serde(&bytes).unwrap()), [0, 0, 0]);
        }
    }

    #[test]
    fn malformed_lengths_and_wrong_extension_degree() {
        assert!(decode(&[0, 0, 0]).is_some());
        for tag in [254, 255] {
            assert!(decode(&[tag, 0, 0]).is_none());
        }
        let mut huge = vec![253];
        huge.extend(u64::MAX.to_le_bytes());
        assert!(decode(&huge).is_none());
        for d in [0, 1, 5, 7, 250] {
            let mut bytes = vec![0, 0, 1, d];
            bytes.resize(4 + d as usize * 8, 0);
            assert!(decode(&bytes).is_none());
            assert!(serde(&bytes).is_none());
        }
    }
}
