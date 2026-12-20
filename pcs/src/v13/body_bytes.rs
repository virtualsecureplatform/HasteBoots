//! Canonical transfer encoding of the typed multiplicity body. The byte
//! order here is independent of the verifier's domain-separated hash frames.
use super::body::*;
use super::kernel::transport::{self, Decode, Storage};

struct Fallible;

impl Storage for Fallible {
    fn empty<T>(count: usize) -> Option<Vec<T>> {
        let mut xs = Vec::new();
        xs.try_reserve_exact(count).ok()?;
        Some(xs)
    }
}

fn count(bytes: &mut &[u8]) -> Option<usize> {
    let (n, rest) = u64::take::<Fallible>(bytes)?;
    *bytes = rest;
    usize::try_from(n).ok()
}

trait Wire: Sized {
    /// Size of the fixed fields and all mandatory vector lengths.
    const MIN: usize;
    const FIXED: bool = true;
    fn size(&self) -> usize {
        Self::MIN
    }
    fn write(&self, out: &mut Vec<u8>);
}

macro_rules! integer {
    ($t:ty) => {
        impl Wire for $t {
            const MIN: usize = size_of::<Self>();
            fn write(&self, out: &mut Vec<u8>) {
                out.extend_from_slice(&self.to_le_bytes());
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
        }
    };
}

transport::records!(record);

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
        transport::complete::<Fallible>(bytes)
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
            let Some(n) = count(&mut bytes) else {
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
        let size = count(&mut bytes)?;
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
