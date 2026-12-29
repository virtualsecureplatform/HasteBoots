//! Replay the bytes carried from one verifier request to the next.
//! Retain only the two current prefixes and one outstanding read. A
//! checkpoint finalizes a clone and leaves no frame on the live stream.

use super::{APPLICATION, FINISH, IDENTITY, Request, SEED};
use crate::audit::part;

const RECEIPT: &[u8] = b"HasteBoots consumed field bytes v1";
const PROTOCOL: &[u8] = b"HasteBoots framed SHAKE256 v1";
const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

fn next<'a>(data: &mut &'a [u8]) -> Option<(u8, &'a [u8], &'a [u8])> {
    Some((*data.split_off_first()?, part(data)?, part(data)?))
}

fn put(dst: &mut Vec<u8>, tag: u8, name: &[u8], message: &[u8]) {
    dst.push(tag);
    for bytes in [name, message] {
        dst.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        dst.extend_from_slice(bytes);
    }
}

// HayateGoldSix.descriptor_eq fixes the entire multiplication table.
// Check the same binomial rule for the quartic control configuration.
fn binomial_basis(mut input: &[u8]) -> Option<u64> {
    let d = crate::audit::take_u64(&mut input)?;
    if !matches!(d, 4 | 6) {
        return None;
    }
    for i in 0..d {
        for j in 0..d {
            for k in 0..d {
                let value: u128 = if k != (i + j) % d {
                    0
                } else if i + j < d {
                    1
                } else {
                    7
                };
                input = input.strip_prefix(&value.to_le_bytes())?;
            }
        }
    }
    input.is_empty().then_some(d)
}

// Parse the new frames only. A challenge may not reuse the type marker
// from a previous request, even if both have the same coefficient count.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Getter {
    Declaration,
    Scalar,
    Vector,
}

#[derive(Default)]
enum Marker {
    #[default]
    Absent,
    Typed(Getter),
    BasisNeeded(Getter),
    Ready(Getter, u64),
}

impl Marker {
    fn append(&mut self, name: &[u8], data: &[u8]) -> Option<()> {
        *self = match (&self, name, data) {
            (Self::Absent, b"typed request kind", b"vector") => Self::Typed(Getter::Vector),
            (Self::Absent, b"typed request kind", b"scalar") => Self::Typed(Getter::Scalar),
            (Self::Typed(get), b"field challenge kind", b"prime vector") => Self::Ready(*get, 1),
            (Self::Typed(get), b"field challenge kind", b"extension vector") => {
                Self::BasisNeeded(*get)
            }
            (Self::Absent, b"field challenge kind", b"extension vector") => {
                Self::BasisNeeded(Getter::Declaration)
            }
            (Self::BasisNeeded(get), b"extension basis", table) => {
                Self::Ready(*get, binomial_basis(table)?)
            }
            (
                Self::Absent,
                b"typed request kind" | b"field challenge kind" | b"extension basis",
                _,
            ) => return None,
            (Self::Absent, _, _) => Self::Absent,
            _ => return None,
        };
        Some(())
    }
}

enum Operation {
    Checkpoint,
    Bytes(u64),
    Field { remaining: u64, consumed: Vec<u8> },
    Receipt(u128),
}

struct Pending {
    reader: u64,
    child: bool,
    label: Vec<u8>,
    op: Operation,
}

#[derive(Default)]
pub(super) struct History {
    pub(super) messages: crate::audit::messages::Messages,
    parent: Vec<u8>,
    profile: Option<[u8; 64]>,
    child: Vec<u8>,
    name: Vec<u8>,
    pending: Option<Pending>,
    extension: Option<u64>,
    receipts: usize,
    checkpoints: usize,
}

impl History {
    fn stream(&mut self, child: bool) -> &mut Vec<u8> {
        if child {
            &mut self.child
        } else {
            &mut self.parent
        }
    }

    fn begin(&mut self, data: &mut &[u8]) -> Option<()> {
        if next(data)? != (0, b"protocol", PROTOCOL) {
            return None;
        }
        let (tag, name, app) = next(data)?;
        if tag != 0 || name != b"application" || app == APPLICATION {
            return None;
        }
        let (tag, name, profile) = next(data)?;
        if tag != 0 || name != b"trusted profile" {
            return None;
        }
        self.profile = Some(profile.try_into().ok()?);
        Some(())
    }

    fn fork(&mut self, name: &[u8], context: &[u8]) -> Option<()> {
        let profile = self.profile?;
        if !self.child.is_empty() {
            return None;
        }
        self.name = name.to_vec();
        put(&mut self.child, 0, b"protocol", PROTOCOL);
        put(&mut self.child, 0, b"application", APPLICATION);
        put(&mut self.child, 0, b"trusted profile", &profile);
        put(&mut self.child, 1, b"child label", name);
        put(&mut self.child, 1, b"child context", context);
        Some(())
    }

    pub(super) fn start(
        &mut self,
        reader: u64,
        input: &[u8],
        child: bool,
        kind: &Request,
        label: &[u8],
    ) -> Option<()> {
        if kind == &Request::Receipt {
            let pending = self.pending.take()?;
            let Operation::Field {
                remaining: 0,
                consumed,
            } = pending.op
            else {
                return None;
            };
            if input.strip_prefix(RECEIPT)? != consumed {
                return None;
            }
            self.messages.coefficients(&pending.label, &consumed)?;
            self.pending = Some(Pending {
                reader,
                child: pending.child,
                label: pending.label,
                op: Operation::Receipt(consumed.len() as u128),
            });
            return Some(());
        }
        if self.pending.is_some() || (child && self.child.is_empty()) {
            return None;
        }
        let mut data = input.strip_prefix(self.stream(child).as_slice())?;
        if self.profile.is_none() {
            self.begin(&mut data)?;
        }
        let mut fork = None;
        let mut marker = Marker::Absent;
        // All intervening response frames are already in the prefix.
        // Only explicit messages and a possible fork may precede the request.
        let (size, tag, message) = loop {
            let start = input.len() - data.len();
            let (tag, name, message) = next(&mut data)?;
            if data.is_empty() {
                if name != label {
                    return None;
                }
                break (start, tag, message);
            }
            if fork.is_some() {
                return None;
            }
            match tag {
                1 => {
                    marker.append(name, message)?;
                    self.messages.append(child, self.extension, name, message)?;
                }
                6 if !child && matches!(marker, Marker::Absent) => fork = Some((name, message)),
                _ => return None,
            }
        };
        if (label == SEED) != fork.is_some() || (label == FINISH && !child) {
            return None;
        }
        if let Some((name, context)) = fork {
            self.fork(name, context)?;
        }
        match (kind, marker) {
            (
                Request::Field {
                    coefficients,
                    degree,
                },
                Marker::Ready(get, d),
            ) if d == *degree => {
                if !coefficients.is_multiple_of(d) || (*coefficients == 0) != (label == IDENTITY) {
                    return None;
                }
                let expected = match coefficients / d {
                    0 if d > 1 => Getter::Declaration,
                    0 => return None,
                    1 => Getter::Scalar,
                    _ => Getter::Vector,
                };
                if get != expected || (d > 1 && *self.extension.get_or_insert(d) != d) {
                    return None;
                }
            }
            (Request::Bytes(_) | Request::Checkpoint, Marker::Absent) => {}
            _ => return None,
        }
        let op = match kind {
            Request::Bytes(n) if tag == 2 && message == n.to_le_bytes() => Operation::Bytes(*n),
            Request::Checkpoint
                if tag == 8 && label == b"parent checkpoint" && message.is_empty() =>
            {
                Operation::Checkpoint
            }
            Request::Field { coefficients, .. }
                if tag == 4
                    && message.len() == 24
                    && message[..16] == (GOLDILOCKS as u128).to_le_bytes()
                    && message[16..] == coefficients.to_le_bytes() =>
            {
                Operation::Field {
                    remaining: *coefficients,
                    consumed: Vec::new(),
                }
            }
            _ => return None,
        };
        if kind != &Request::Checkpoint {
            self.messages.draw(label)?;
        }
        let stream = self.stream(child);
        let end = if kind == &Request::Checkpoint {
            size
        } else {
            input.len()
        };
        stream.extend_from_slice(input.get(stream.len()..end)?);
        self.pending = Some(Pending {
            reader,
            child,
            label: label.to_vec(),
            op,
        });
        Some(())
    }

    pub(super) fn output(&mut self, reader: u64, offset: u128, bytes: &[u8]) -> Option<()> {
        let mut pending = self.pending.take()?;
        if pending.reader != reader {
            return None;
        }
        match &mut pending.op {
            Operation::Field {
                remaining,
                consumed,
            } => {
                if offset != consumed.len() as u128 || *remaining == 0 {
                    return None;
                }
                let candidate = u64::from_le_bytes(bytes.try_into().ok()?);
                if candidate < GOLDILOCKS {
                    *remaining -= 1;
                }
                consumed.extend_from_slice(bytes);
                self.pending = Some(pending);
            }
            Operation::Receipt(size) if offset == 0 && bytes.len() == 64 => {
                let mut receipt = [0u8; 80];
                receipt[..16].copy_from_slice(&size.to_le_bytes());
                receipt[16..].copy_from_slice(bytes);
                put(self.stream(pending.child), 5, &pending.label, &receipt);
                self.receipts += 1;
            }
            Operation::Bytes(n) if offset == 0 && bytes.len() as u64 == *n => {
                if pending.label == FINISH {
                    if *n != 64 {
                        return None;
                    }
                    put(&mut self.parent, 7, &self.name, bytes);
                    self.child.clear();
                } else {
                    put(self.stream(pending.child), 3, &pending.label, bytes);
                    if pending.label == SEED {
                        if *n != 64 {
                            return None;
                        }
                        put(&mut self.child, 1, b"parent seed", bytes);
                    }
                }
            }
            Operation::Checkpoint if offset == 0 && bytes.len() == 64 => self.checkpoints += 1,
            _ => return None,
        }
        Some(())
    }

    pub(super) fn trusted(&self) -> (&[u8; 64], &[u8], &[u8]) {
        let mut data = self.parent.as_slice();
        let profile = self.profile.as_ref().expect("missing parent profile");
        let mut found = None;
        while !data.is_empty() {
            let (tag, label, message) = next(&mut data).expect("malformed parent frame");
            if tag == 1 && label == b"classical trusted profile" {
                let header = &self.parent[..self.parent.len() - data.len()];
                assert!(
                    found.replace((message, header)).is_none(),
                    "multiple parent profiles"
                );
            }
        }
        let (message, header) = found.expect("missing parent profile bytes");
        (profile, message, header)
    }

    pub(super) fn check(&self) {
        assert!(self.pending.is_none(), "unconsumed verifier read");
        assert!(self.child.is_empty(), "unfinished child stream");
        eprintln!(
            "audit linked_field_receipts={} checkpoints={}",
            self.receipts, self.checkpoints
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header() -> Vec<u8> {
        let mut x = Vec::new();
        put(&mut x, 0, b"protocol", PROTOCOL);
        put(&mut x, 0, b"application", b"test");
        put(&mut x, 0, b"trusted profile", &[0; 64]);
        x
    }

    fn bytes(h: &mut History, reader: u64, prefix: &[u8]) -> Option<()> {
        let mut x = prefix.to_vec();
        put(&mut x, 2, b"positions", &8u64.to_le_bytes());
        h.start(reader, &x, false, &Request::Bytes(8), b"positions")
    }

    #[test]
    fn checks_exact_prior_query_and_response_including_non_challenge_frames() {
        let valid = |index: usize| {
            let mut h = History::default();
            let mut x = header();
            put(&mut x, 1, b"commit", &[3; 64]);
            bytes(&mut h, 1, &x).unwrap();
            h.output(1, 0, &[6; 8]).unwrap();
            if index == 1 {
                *x.last_mut().unwrap() ^= 1;
            }
            put(&mut x, 2, b"positions", &8u64.to_le_bytes());
            if index == 2 {
                *x.last_mut().unwrap() ^= 1;
            }
            put(&mut x, 3, b"positions", &[6; 8]);
            if index == 3 {
                *x.last_mut().unwrap() ^= 1;
            }
            bytes(&mut h, 2, &x).is_some()
        };
        assert!(valid(0));
        for j in 1..=3 {
            assert!(!valid(j));
        }
    }

    fn descriptor(d: usize) -> Vec<u8> {
        let mut buf = vec![0; 8 + 16 * d.pow(3)];
        buf[..8].copy_from_slice(&(d as u64).to_le_bytes());
        for i in 0..d {
            for j in 0..d {
                let n = (i * d + j) * d + (i + j) % d;
                buf[8 + 16 * n] = if i + j < d { 1 } else { 7 };
            }
        }
        buf
    }

    #[test]
    fn verifies_every_byte_of_the_bound_table() {
        for d in [4, 6] {
            let mut basis = descriptor(d);
            assert_eq!(binomial_basis(&basis), Some(d as u64));
            for i in 0..basis.len() {
                basis[i] ^= 1;
                assert_eq!(binomial_basis(&basis), None, "degree {d} at offset {i}");
                basis[i] ^= 1;
            }
            assert_eq!(binomial_basis(&basis[1..]), None);
            basis.push(0);
            assert_eq!(binomial_basis(&basis), None);
        }
        assert_eq!(binomial_basis(&descriptor(5)), None);
    }

    #[test]
    fn fresh_adjacent_type_markers_and_complete_extension_elements() {
        let verify = |markers: &[(&[u8], &[u8])], count: u64, degree, label: &[u8]| {
            let mut h = History::default();
            let mut x = header();
            for &(name, msg) in markers {
                put(&mut x, 1, name, msg);
            }
            let mut shape = (GOLDILOCKS as u128).to_le_bytes().to_vec();
            shape.extend_from_slice(&count.to_le_bytes());
            put(&mut x, 4, label, &shape);
            h.start(
                1,
                &x,
                false,
                &Request::Field {
                    coefficients: count,
                    degree,
                },
                label,
            )
            .is_some()
        };
        let basis = descriptor(6);
        let table: (&[u8], &[u8]) = (b"extension basis", &basis);
        let kind: (&[u8], &[u8]) = (b"field challenge kind", b"extension vector");
        let prime: (&[u8], &[u8]) = (b"field challenge kind", b"prime vector");
        let scalar: (&[u8], &[u8]) = (b"typed request kind", b"scalar");
        let vector: (&[u8], &[u8]) = (b"typed request kind", b"vector");
        assert!(verify(&[scalar, kind, table], 6, 6, b"alpha"));
        assert!(!verify(&[kind, table], 6, 6, b"alpha"));
        assert!(!verify(&[vector, kind, table], 6, 6, b"alpha"));
        assert!(!verify(&[scalar, prime], 6, 1, b"taus"));
        assert!(!verify(&[vector, kind, table], 0, 6, IDENTITY));
        assert!(verify(&[kind, table], 0, 6, IDENTITY));
        assert!(verify(&[vector, prime], 6, 1, b"taus"));
        assert!(!verify(&[], 6, 1, b"taus"));
        assert!(!verify(&[kind], 6, 6, b"alpha"));
        assert!(!verify(&[table, kind], 6, 6, b"alpha"));
        assert!(!verify(&[prime, table], 6, 6, b"alpha"));
        assert!(!verify(
            &[scalar, kind, table, (b"extra", b"")],
            6,
            6,
            b"alpha"
        ));
        assert!(!verify(&[scalar, kind, table], 5, 6, b"alpha"));
        assert!(!verify(&[kind, table], 0, 6, b"alpha"));
        assert!(!verify(&[kind, table], 6, 6, IDENTITY));
        assert!(!verify(&[prime], 0, 1, IDENTITY));
    }

    fn field(missing: bool, count: u128, digest: u8) -> Option<()> {
        let mut h = History::default();
        let mut x = header();
        let mut shape = (GOLDILOCKS as u128).to_le_bytes().to_vec();
        shape.extend_from_slice(&1u64.to_le_bytes());
        put(&mut x, 1, b"typed request kind", b"scalar");
        put(&mut x, 1, b"field challenge kind", b"prime vector");
        put(&mut x, 4, b"tau", &shape);
        h.start(
            1,
            &x,
            false,
            &Request::Field {
                coefficients: 1,
                degree: 1,
            },
            b"tau",
        )?;
        h.output(1, 0, &GOLDILOCKS.to_le_bytes())?;
        h.output(1, 8, &7u64.to_le_bytes())?;
        let mut data = RECEIPT.to_vec();
        if !missing {
            data.extend_from_slice(&GOLDILOCKS.to_le_bytes());
        }
        data.extend_from_slice(&7u64.to_le_bytes());
        h.start(2, &data, false, &Request::Receipt, &[])?;
        h.output(2, 0, &[9; 64])?;
        let mut receipt = count.to_le_bytes().to_vec();
        receipt.extend_from_slice(&[digest; 64]);
        put(&mut x, 5, b"tau", &receipt);
        bytes(&mut h, 3, &x)
    }

    #[test]
    fn binds_every_rejected_word_and_checks_the_next_receipt() {
        assert!(field(false, 16, 9).is_some());
        assert!(field(true, 16, 9).is_none());
        assert!(field(false, 8, 9).is_none());
        assert!(field(false, 16, 8).is_none());
    }
}
