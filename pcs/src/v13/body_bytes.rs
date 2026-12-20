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

trait WireSize: Sized {
    /// Size of the fixed fields and all mandatory vector lengths.
    const MIN: usize;
    const FIXED: bool = true;
    fn size(&self) -> usize {
        Self::MIN
    }
}

macro_rules! integer {
    ($t:ty) => {
        impl WireSize for $t {
            const MIN: usize = size_of::<Self>();
        }
    };
}
integer!(u16);
integer!(u32);
integer!(u64);

impl WireSize for Hash {
    const MIN: usize = 64;
}

impl<T: WireSize, const N: usize> WireSize for [T; N] {
    const MIN: usize = T::MIN * N;
    const FIXED: bool = T::FIXED;
    fn size(&self) -> usize {
        if Self::FIXED {
            Self::MIN
        } else {
            self.iter().map(T::size).sum()
        }
    }
}

impl<T: WireSize> WireSize for Vec<T> {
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
}

macro_rules! record {
    ($t:ty, $($field:ident : $ty:ty),+ $(,)?) => {
        impl WireSize for $t {
            const MIN: usize = 0 $(+ <$ty as WireSize>::MIN)+;
            const FIXED: bool = true $(&& <$ty as WireSize>::FIXED)+;
            fn size(&self) -> usize {
                0 $(+ self.$field.size())+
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
        transport::body_bytes(self, self.encoded_len())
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

impl Fields {
    /// Transfer size including the prefix length. Frame validation is separate.
    pub fn encoded_len(&self) -> usize {
        8 + self.prefix.len() + self.body.encoded_len()
    }

    /// Encode the header byte count, transcript frames and multiplicity body.
    /// Reject structurally invalid frames even for locally constructed fields.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        transport::fields_bytes(self, self.encoded_len())
    }

    /// Parse the fixed-profile fields, requiring exact end of input.
    pub fn from_bytes(mut bytes: &[u8]) -> Option<Self> {
        let size = count(&mut bytes)?;
        let (prefix, body) = bytes.split_at_checked(size)?;
        if !transport::valid_frames(prefix) {
            return None;
        }
        let body = Body::from_bytes(body)?;
        Some(Self {
            prefix: prefix.to_vec(),
            body,
        })
    }
}
