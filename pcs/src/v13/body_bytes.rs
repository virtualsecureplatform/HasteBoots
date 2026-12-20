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

impl Body {
    /// Exact number of bytes, counting nested path lengths without walking the nodes.
    pub fn encoded_len(&self) -> usize {
        transport::body_size(self)
    }

    /// Encode fields in declaration order, with little-endian integers,
    /// no array padding and a u64 element count before each vector.
    pub fn to_bytes(&self) -> Vec<u8> {
        transport::encode_body(self)
    }

    /// Parse one complete body. This checks structure only. Authentication,
    /// query counts and polynomial relations belong to the verifier.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < transport::body_minimum() {
            return None;
        }
        transport::complete::<Fallible>(bytes)
    }
}

impl Fields {
    /// Transfer size including the prefix length. Frame validation is separate.
    pub fn encoded_len(&self) -> usize {
        transport::fields_size(self)
    }

    /// Encode the header byte count, transcript frames and multiplicity body.
    /// Reject structurally invalid frames even for locally constructed fields.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        transport::encode_fields(self)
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
