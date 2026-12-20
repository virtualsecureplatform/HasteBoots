//! Structural reader for the registered transfer format. Every step
//! returns the remaining suffix and checks bounds before slicing.
use super::body::*;

/// The public structural decoder supports oversized in-memory records
/// with fallible allocation. The prepaid route first caps the entire
/// input and can reserve directly, even for nested vectors.
pub(crate) trait Storage {
    fn empty<T>(count: usize) -> Option<Vec<T>>;
}

pub(crate) struct Bounded;

impl Storage for Bounded {
    fn empty<T>(count: usize) -> Option<Vec<T>> {
        Some(Vec::with_capacity(count))
    }
}

pub(crate) trait Decode: Sized {
    fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])>;
}

fn chunk<const N: usize>(bytes: &[u8]) -> Option<([u8; N], &[u8])> {
    if bytes.len() < N {
        return None;
    }
    let (head, tail) = bytes.split_at(N);
    let mut block = [0; N];
    block.copy_from_slice(head);
    Some((block, tail))
}

macro_rules! integer {
    ($t:ty, $n:literal) => {
        impl Decode for $t {
            fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])> {
                let Some((block, rest)) = chunk::<$n>(bytes) else {
                    return None;
                };
                Some((Self::from_le_bytes(block), rest))
            }
        }
    };
}
integer!(u16, 2);
integer!(u32, 4);
integer!(u64, 8);

impl Decode for Hash {
    fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])> {
        chunk::<64>(bytes)
    }
}

fn fixed<S: Storage, T: Decode, const N: usize>(
    mut bytes: &[u8],
    mut out: [T; N],
) -> Option<([T; N], &[u8])> {
    let mut i = 0;
    while i < N {
        let Some((cell, tail)) = T::take::<S>(bytes) else {
            return None;
        };
        out[i] = cell;
        bytes = tail;
        i += 1;
    }
    Some((out, bytes))
}

macro_rules! cells {
    ($t:ty, $zero:expr) => {
        impl<const N: usize> Decode for [$t; N] {
            fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])> {
                fixed::<S, $t, N>(bytes, [$zero; N])
            }
        }
    };
}
cells!(u64, 0);
cells!(Scalar, [0; 4]);
cells!(Polynomial, [[0; 4]; 3]);
cells!([Scalar; 4], [[0; 4]; 4]);

// These two arrays contain non-Copy elements.
fn four<S: Storage, T: Decode>(bytes: &[u8]) -> Option<([T; 4], &[u8])> {
    let Some((a, bytes)) = T::take::<S>(bytes) else {
        return None;
    };
    let Some((b, bytes)) = T::take::<S>(bytes) else {
        return None;
    };
    let Some((c, bytes)) = T::take::<S>(bytes) else {
        return None;
    };
    let Some((d, bytes)) = T::take::<S>(bytes) else {
        return None;
    };
    Some(([a, b, c, d], bytes))
}

impl Decode for [Descriptor; 4] {
    fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])> {
        four::<S, Descriptor>(bytes)
    }
}

impl Decode for [Vec<Scalar>; 4] {
    fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])> {
        four::<S, Vec<Scalar>>(bytes)
    }
}

fn vector<S: Storage, T: Decode>(bytes: &[u8], width: usize) -> Option<(Vec<T>, &[u8])> {
    let Some((count, rest)) = u64::take::<S>(bytes) else {
        return None;
    };
    // Do the comparison before narrowing to usize or allocating.
    if count > (rest.len() / width) as u64 {
        return None;
    }
    let Some(xs) = S::empty::<T>(count as usize) else {
        return None;
    };
    fill::<S, T>(rest, count as usize, xs)
}

fn fill<S: Storage, T: Decode>(
    mut rest: &[u8],
    count: usize,
    mut xs: Vec<T>,
) -> Option<(Vec<T>, &[u8])> {
    let mut i = 0;
    while i < count {
        let Some((cell, tail)) = T::take::<S>(rest) else {
            return None;
        };
        xs.push(cell);
        rest = tail;
        i += 1;
    }
    Some((xs, rest))
}

macro_rules! vector_of {
    ($item:ty, $width:literal) => {
        impl Decode for Vec<$item> {
            fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])> {
                vector::<S, $item>(bytes, $width)
            }
        }
    };
}
vector_of!(Hash, 64);
vector_of!(Vec<Hash>, 8);
vector_of!(Scalar, 32);
vector_of!([u64; 16], 128);
vector_of!([Scalar; 2], 64);
vector_of!([Scalar; 8], 256);

macro_rules! reader {
    ($t:ty, $($field:ident : $ty:ty),+ $(,)?) => {
        impl Decode for $t {
            fn take<S: Storage>(bytes: &[u8]) -> Option<(Self, &[u8])> {
                $(let Some(($field, bytes)) = <$ty as Decode>::take::<S>(bytes) else {
                    return None;
                };)+
                Some((Self { $($field,)+ }, bytes))
            }
        }
    };
}

// One field order for the reader and writer.
macro_rules! records {
    ($record:ident) => {
        $record!(Gate, y: Scalar, polys: [[Scalar; 4]; 11], sent: [Scalar; 4]);
        $record!(Descriptor, tree: Hash, slot: u32, count: u32);
        $record!(Stage<2>, checks: [Polynomial; 2], next_root: Hash, ood: Scalar, nonce: u64);
        $record!(Stage<3>, checks: [Polynomial; 3], next_root: Hash, ood: Scalar, nonce: u64);
        $record!(Base, rows: [Vec<[u64; 4]>; 4], masks: Vec<[u64; 16]>, paths: Vec<Vec<Hash>>, mask_path: Vec<Hash>);
        $record!(Opening<8>, blocks: Vec<[Scalar; 8]>, path: Vec<Hash>);
        $record!(Opening<2>, blocks: Vec<[Scalar; 2]>, path: Vec<Hash>);
        $record!(Final, poly: [Scalar; 64], nonce: u64, opening: Opening<2>);
        $record!(Proof, initial: Stage<2>, second: Stage<3>, third: Stage<3>, terminal: Polynomial,
            first_path: Base, second_path: Opening<8>, third_path: Opening<8>, last: Final);
        $record!(Body, gates: Gate, cross: [Scalar; 12], groups: [Descriptor; 4],
            flags: u16, root: Hash, mask: Scalar, proof: Proof);
    };
}
records!(reader);

pub(crate) fn complete<S: Storage>(bytes: &[u8]) -> Option<Body> {
    let Some((body, rest)) = Body::take::<S>(bytes) else {
        return None;
    };
    if !rest.is_empty() {
        return None;
    }
    Some(body)
}

/// Bind the exact installed output and prefix, then decode a single
/// body. The size ceiling covers the full honest registered profile.
pub fn response(
    expected: &[u64; 729],
    prior: &[u8],
    output: &[u64; 729],
    bytes: &[u8],
) -> Option<Body> {
    if bytes.len() > 532009 || !super::whir_output(expected, output) {
        return None;
    }
    let Some((size, rest)) = u64::take::<Bounded>(bytes) else {
        return None;
    };
    if size != prior.len() as u64 || !super::same_prefix(rest, prior) {
        return None;
    }
    complete::<Bounded>(rest.split_at(prior.len()).1)
}

// The frame tag is followed by a label and a payload. Both lengths are
// unsigned little-endian byte counts, independent of the proof vectors.
fn skip_string(bytes: &[u8]) -> Option<&[u8]> {
    let Some((n, rest)) = u64::take::<Bounded>(bytes) else {
        return None;
    };
    if n > rest.len() as u64 {
        return None;
    }
    Some(rest.split_at(n as usize).1)
}

pub(crate) fn valid_frames(mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        if bytes[0] >= 9 {
            return false;
        }
        let Some(rest) = skip_string(bytes.split_at(1).1) else {
            return false;
        };
        let Some(tail) = skip_string(rest) else {
            return false;
        };
        bytes = tail;
    }
    true
}

pub(crate) trait Emit {
    fn write(&self, out: &mut Vec<u8>);
}

macro_rules! emit_integer {
    ($t:ty) => {
        impl Emit for $t {
            fn write(&self, out: &mut Vec<u8>) {
                out.extend_from_slice(&self.to_le_bytes());
            }
        }
    };
}
emit_integer!(u16);
emit_integer!(u32);
emit_integer!(u64);

impl Emit for Hash {
    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self);
    }
}

fn sequence<T: Emit>(items: &[T], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < items.len() {
        items[i].write(out);
        i += 1;
    }
}

impl<T: Emit, const N: usize> Emit for [T; N] {
    fn write(&self, out: &mut Vec<u8>) {
        sequence(self, out);
    }
}

impl<T: Emit> Emit for Vec<T> {
    fn write(&self, out: &mut Vec<u8>) {
        (self.len() as u64).write(out);
        sequence(self, out);
    }
}

macro_rules! emit_record {
    ($t:ty, $($field:ident : $ty:ty),+ $(,)?) => {
        impl Emit for $t {
            fn write(&self, out: &mut Vec<u8>) {
                $(self.$field.write(out);)+
            }
        }
    };
}

records!(emit_record);

pub(crate) fn body_bytes(message: &Body, capacity: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(capacity);
    message.write(&mut out);
    out
}

pub(crate) fn fields_bytes(fields: &Fields, capacity: usize) -> Option<Vec<u8>> {
    if !valid_frames(&fields.prefix) {
        return None;
    }
    let mut out = Vec::with_capacity(capacity);
    (fields.prefix.len() as u64).write(&mut out);
    out.extend_from_slice(&fields.prefix);
    fields.body.write(&mut out);
    Some(out)
}

// Count the variable data without traversing authentication nodes. The
// minimum includes the fixed arrays, records and outer vector lengths.
pub(crate) fn body_minimum() -> usize {
    5674
}

fn cells_in<T>(items: &[Vec<T>]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < items.len() {
        n += items[i].len();
        i += 1;
    }
    n
}

fn base_size(base: &Base) -> usize {
    32 * cells_in(&base.rows)
        + 128 * base.masks.len()
        + 8 * base.paths.len()
        + 64 * cells_in(&base.paths)
        + 64 * base.mask_path.len()
}

fn opening_size<const N: usize>(opening: &Opening<N>) -> usize {
    32 * N * opening.blocks.len() + 64 * opening.path.len()
}

pub(crate) fn body_size(message: &Body) -> usize {
    let proof = &message.proof;
    body_minimum()
        + base_size(&proof.first_path)
        + opening_size(&proof.second_path)
        + opening_size(&proof.third_path)
        + opening_size(&proof.last.opening)
}

pub(crate) fn fields_size(fields: &Fields) -> usize {
    8 + fields.prefix.len() + body_size(&fields.body)
}

pub(crate) fn encode_body(message: &Body) -> Vec<u8> {
    body_bytes(message, body_size(message))
}

pub(crate) fn encode_fields(fields: &Fields) -> Option<Vec<u8>> {
    fields_bytes(fields, fields_size(fields))
}

/// Parse one standalone body with the same field order and end-of-input
/// check as the online decoder. This adapter has no service size ceiling.
pub(crate) fn decode_body<S: Storage>(bytes: &[u8]) -> Option<Body> {
    if bytes.len() < body_minimum() {
        return None;
    }
    complete::<S>(bytes)
}

/// Offline structural decoding. Keep the input borrowed through framing
/// and body checks, then reserve the exact prefix length before copying.
pub(crate) fn decode_fields<S: Storage>(bytes: &[u8]) -> Option<Fields> {
    let Some((size, rest)) = u64::take::<S>(bytes) else {
        return None;
    };
    if size > rest.len() as u64 {
        return None;
    }
    let (prefix, data) = rest.split_at(size as usize);
    if !valid_frames(prefix) {
        return None;
    }
    let Some(body) = decode_body::<S>(data) else {
        return None;
    };
    let Some(mut owned) = S::empty::<u8>(prefix.len()) else {
        return None;
    };
    owned.extend_from_slice(prefix);
    Some(Fields {
        prefix: owned,
        body,
    })
}
