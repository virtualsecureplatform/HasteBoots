//! Canonical transfer encoding of the typed multiplicity body. The byte
//! order here is independent of the verifier's domain-separated hash frames.
use super::body::*;

trait Wire: Sized {
    /// Lower bound used before reserving space for untrusted vector counts.
    const MIN: usize;
    const FIXED: bool = true;
    fn size(&self) -> usize {
        Self::MIN
    }
    fn write(&self, out: &mut Vec<u8>);
    fn read(input: &mut &[u8]) -> Option<Self>;
}

macro_rules! integer {
    ($t:ty) => {
        impl Wire for $t {
            const MIN: usize = size_of::<Self>();
            fn write(&self, out: &mut Vec<u8>) {
                out.extend_from_slice(&self.to_le_bytes());
            }
            fn read(input: &mut &[u8]) -> Option<Self> {
                let (word, rest) = input.split_first_chunk()?;
                *input = rest;
                Some(Self::from_le_bytes(*word))
            }
        }
    };
}
integer!(u16);
integer!(u32);
integer!(u64);

impl Wire for Hash {
    const MIN: usize = 64;
    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self);
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        let (hash, rest) = input.split_first_chunk()?;
        *input = rest;
        Some(*hash)
    }
}

impl<T: Wire, const N: usize> Wire for [T; N] {
    const MIN: usize = T::MIN * N;
    const FIXED: bool = T::FIXED;
    fn size(&self) -> usize {
        if Self::FIXED {
            Self::MIN
        } else {
            self.iter().map(T::size).sum()
        }
    }
    fn write(&self, out: &mut Vec<u8>) {
        for x in self {
            x.write(out);
        }
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        let mut cells = [const { None }; N];
        for x in &mut cells {
            *x = Some(T::read(input)?);
        }
        Some(cells.map(Option::unwrap))
    }
}

impl<T: Wire> Wire for Vec<T> {
    const MIN: usize = 8;
    const FIXED: bool = false;
    fn size(&self) -> usize {
        Self::MIN
            + if T::FIXED {
                self.len() * T::MIN
            } else {
                self.iter().map(T::size).sum()
            }
    }
    fn write(&self, out: &mut Vec<u8>) {
        (self.len() as u64).write(out);
        for x in self {
            x.write(out);
        }
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        let count = usize::try_from(u64::read(input)?).ok()?;
        if count > input.len() / T::MIN {
            return None;
        }
        let mut xs = Vec::new();
        xs.try_reserve_exact(count).ok()?;
        for _ in 0..count {
            xs.push(T::read(input)?);
        }
        Some(xs)
    }
}

macro_rules! record {
    ($t:ty, $($field:ident : $ty:ty),+ $(,)?) => {
        impl Wire for $t {
            const MIN: usize = 0 $(+ <$ty as Wire>::MIN)+;
            const FIXED: bool = true $(&& <$ty as Wire>::FIXED)+;
            fn size(&self) -> usize {
                0 $(+ self.$field.size())+
            }
            fn write(&self, out: &mut Vec<u8>) {
                $(self.$field.write(out);)+
            }
            fn read(input: &mut &[u8]) -> Option<Self> {
                Some(Self { $($field: <$ty as Wire>::read(input)?,)+ })
            }
        }
    };
}

record!(Gate, y: Scalar, polys: [[Scalar; 4]; 11], sent: [Scalar; 4]);
record!(Descriptor, tree: Hash, slot: u32, count: u32);
record!(Stage<2>, checks: [Polynomial; 2], next_root: Hash, ood: Scalar, nonce: u64);
record!(Stage<3>, checks: [Polynomial; 3], next_root: Hash, ood: Scalar, nonce: u64);
record!(Base, rows: [Vec<[u64; 4]>; 4], masks: Vec<[u64; 16]>, paths: Vec<Vec<Hash>>, mask_path: Vec<Hash>);
record!(Opening<8>, blocks: Vec<[Scalar; 8]>, path: Vec<Hash>);
record!(Opening<2>, blocks: Vec<[Scalar; 2]>, path: Vec<Hash>);
record!(Final, poly: [Scalar; 64], nonce: u64, opening: Opening<2>);
record!(Proof, initial: Stage<2>, second: Stage<3>, third: Stage<3>, terminal: Polynomial,
    first_path: Base, second_path: Opening<8>, third_path: Opening<8>, last: Final);
record!(Body, gates: Gate, cross: [Scalar; 12], groups: [Descriptor; 4],
    flags: u16, root: Hash, mask: Scalar, proof: Proof);

impl Body {
    /// Exact number of bytes, counting nested path lengths without walking the nodes.
    pub fn encoded_len(&self) -> usize {
        self.size()
    }

    /// Encode fields in declaration order, with little-endian integers,
    /// no array padding and a u64 element count before each vector.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.encoded_len());
        self.write(&mut out);
        out
    }

    /// Parse one complete body. This checks structure only. Authentication,
    /// query counts and polynomial relations belong to the verifier.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < Self::MIN {
            return None;
        }
        let mut input = bytes;
        let result = Self::read(&mut input)?;
        input.is_empty().then_some(result)
    }
}

/// The kind byte is followed by two length-prefixed byte strings.
fn valid_frames(mut bytes: &[u8]) -> bool {
    while let Some((&kind, rest)) = bytes.split_first() {
        if kind >= 9 {
            return false;
        }
        bytes = rest;
        for _ in 0..2 {
            let Some(n) = u64::read(&mut bytes).and_then(|n| usize::try_from(n).ok()) else {
                return false;
            };
            let Some(rest) = bytes.get(n..) else {
                return false;
            };
            bytes = rest;
        }
    }
    true
}

impl Fields {
    /// Transfer size including the prefix length. Frame validation is separate.
    pub fn encoded_len(&self) -> usize {
        8 + self.prefix.len() + self.body.encoded_len()
    }

    /// Encode the header byte count, transcript frames and multiplicity body.
    /// Reject structurally invalid frames even for locally constructed fields.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        if !valid_frames(&self.prefix) {
            return None;
        }
        let mut out = Vec::with_capacity(self.encoded_len());
        (self.prefix.len() as u64).write(&mut out);
        out.extend_from_slice(&self.prefix);
        self.body.write(&mut out);
        Some(out)
    }

    /// Parse the fixed-profile fields, requiring exact end of input.
    pub fn from_bytes(mut bytes: &[u8]) -> Option<Self> {
        let size = usize::try_from(u64::read(&mut bytes)?).ok()?;
        let (prefix, body) = bytes.split_at_checked(size)?;
        if !valid_frames(prefix) {
            return None;
        }
        let body = Body::from_bytes(body)?;
        Some(Self {
            prefix: prefix.to_vec(),
            body,
        })
    }
}
