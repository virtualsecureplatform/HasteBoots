//! Byte sizes at the registered clock boundary. A typed proof is charged
//! for its structural encoding even if its field values are rejected.
use super::body::{Base, Fields, Hash, Opening};

fn path_cells(paths: &[Vec<Hash>]) -> Option<usize> {
    let mut total = 0usize;
    let mut i = 0;
    while i < paths.len() {
        let Some(next) = total.checked_add(paths[i].len()) else {
            return None;
        };
        total = next;
        i += 1;
    }
    Some(total)
}

// With at most usize::MAX nested cells, every intermediate below fits
// in u128. The final narrowing check also covers the constant fields.
fn base_bytes(base: &Base, cells: usize) -> u128 {
    let rows = base.rows[0].len() as u128
        + base.rows[1].len() as u128
        + base.rows[2].len() as u128
        + base.rows[3].len() as u128;
    32 * rows
        + 128 * base.masks.len() as u128
        + 8 * base.paths.len() as u128
        + 64 * cells as u128
        + 64 * base.mask_path.len() as u128
}

fn opening_bytes<const N: usize>(opening: &Opening<N>) -> u128 {
    32 * N as u128 * opening.blocks.len() as u128 + 64 * opening.path.len() as u128
}

impl Fields {
    /// Number of bytes in the length-prefixed structural encoding, without
    /// validating, hashing or copying the proof. Returns None if the length
    /// does not fit in usize. Only lengths of vectors are inspected.
    pub fn payload_size(&self) -> Option<usize> {
        let proof = &self.body.proof;
        let Some(cells) = path_cells(&proof.first_path.paths) else {
            return None;
        };
        let n = 8
            + self.prefix.len() as u128
            + super::transport::body_minimum() as u128
            + base_bytes(&proof.first_path, cells)
            + opening_bytes(&proof.second_path)
            + opening_bytes(&proof.third_path)
            + opening_bytes(&proof.last.opening);
        if n > usize::MAX as u128 {
            None
        } else {
            Some(n as usize)
        }
    }
}

use super::resources::WeightedCost;

impl WeightedCost {
    /// Add two 256-bit amounts without discarding a carry.
    pub fn checked_sum(&self, rhs: &Self) -> Option<Self> {
        let Some(high) = self.high.checked_add(rhs.high) else {
            return None;
        };
        if let Some(low) = self.low.checked_add(rhs.low) {
            return Some(Self { low, high });
        }
        let Some(next) = high.checked_add(1) else {
            return None;
        };
        let low = rhs.low - (u128::MAX - self.low) - 1;
        Some(Self { low, high: next })
    }
}

/// Logical payload bytes across the registered clock interface. The two
/// directions are relative to the driving program. Counts include denied
/// attempts, with no response payload for denial or an invalid slot.
pub struct Transfers {
    /// Raw query bytes, statement words and submitted proof bytes.
    pub sent: WeightedCost,
    /// Oracle outputs, issued salts and packets, decision bytes, and
    /// locally prepared output words and proof bytes.
    pub received: WeightedCost,
}

impl Transfers {
    /// A pair of lengths for one transfer.
    pub fn single(sent: u128, received: u128) -> Self {
        Self {
            sent: WeightedCost { low: sent, high: 0 },
            received: WeightedCost {
                low: received,
                high: 0,
            },
        }
    }

    /// Accumulate segments. All payloads in a u128 clock horizon fit.
    pub fn checked_sum(&self, rhs: &Self) -> Option<Self> {
        let Some(sent) = self.sent.checked_sum(&rhs.sent) else {
            return None;
        };
        let Some(received) = self.received.checked_sum(&rhs.received) else {
            return None;
        };
        Some(Self { sent, received })
    }
}

use super::{
    Command, Submitted,
    clock::{self, Access, Endpoint, Resume},
    control::{Oracle, Response},
    device::{Inspect, Port, Source, Storage},
    retained::{Pair, RegisteredRequest, RegisteredSubmission},
};

// Structural payload only. The operation tag and slot are part of the
// instruction. The issued packet contains 95 SHAKE256 digests and a salt.
fn typed_size(cmd: &Command<Pair, RegisteredSubmission>) -> Option<u128> {
    match cmd {
        Command::Register(_) => Some(8 * 1458),
        Command::Submit(msg) => {
            let Some(n) = msg.request.proof.payload_size() else {
                return None;
            };
            Some(8 * (1458 + 729) + n as u128)
        }
    }
}

fn reply_size<D>(reply: &Option<Response<'_, D>>) -> u128 {
    match reply {
        Some(Response::Issued(_, _)) => 32 + 64 * (16 + 13 + 18 + 25 + 23),
        Some(Response::Decision(_)) => 1,
        _ => 0,
    }
}

fn prepared_size(proof: &Option<RegisteredRequest<Fields>>) -> Option<u128> {
    match proof {
        None => Some(0),
        Some(msg) => {
            let Some(n) = msg.proof.payload_size() else {
                return None;
            };
            Some(8 * 729 + n as u128)
        }
    }
}

fn append(
    log: &Option<Transfers>,
    sent: Option<u128>,
    received: Option<u128>,
) -> Option<Transfers> {
    let Some(first) = log else { return None };
    let Some(a) = sent else { return None };
    let Some(b) = received else { return None };
    first.checked_sum(&Transfers::single(a, b))
}

/// A separate opt-in adapter. A failed count invalidates the report
/// without changing service behaviour or calling any continuation twice.
pub(crate) struct Meter<E> {
    inner: E,
    pub(crate) log: Option<Transfers>,
}

impl<E> Meter<E> {
    pub(crate) fn new(inner: E) -> Self {
        Self {
            inner,
            log: Some(Transfers::single(0, 0)),
        }
    }
}

impl<D, E: Endpoint<D>> Endpoint<D> for Meter<E> {
    fn read(&mut self, input: &[u8], output: &mut [u8]) -> Option<()> {
        let result = self.inner.read(input, output);
        let n = if result.is_some() { output.len() } else { 0 };
        self.log = append(&self.log, Some(input.len() as u128), Some(n as u128));
        result
    }

    fn execute(
        &mut self,
        index: usize,
        command: Command<Pair, RegisteredSubmission>,
    ) -> Option<Response<'_, D>> {
        let sent = typed_size(&command);
        let result = self.inner.execute(index, command);
        self.log = append(&self.log, sent, Some(reply_size(&result)));
        result
    }

    fn submit(&mut self, index: usize, request: Submitted<'_>) -> Option<Response<'_, D>> {
        let sent = 8 * (1458 + 729) + request.fields.len() as u128;
        let result = self.inner.submit(index, request);
        self.log = append(&self.log, Some(sent), Some(reply_size(&result)));
        result
    }

    fn prepare(&mut self, index: usize) -> Option<RegisteredRequest<Fields>> {
        let result = self.inner.prepare(index);
        self.log = append(&self.log, Some(0), prepared_size(&result));
        result
    }
}

impl<C: Storage, P: Source<C>, O: Oracle, S, Q, T> Access<S, Q, clock::Request<T>>
    for Meter<Port<C, P, O>>
where
    Q: Inspect<C::Key, S>,
    T: Resume<S, C::Packet>,
{
    fn public_key(&self, pending: Q) -> S {
        <Port<C, P, O> as Access<S, Q, clock::Request<T>>>::public_key(&self.inner, pending)
    }

    fn issue(&mut self, pending: clock::Request<T>) -> Option<S> {
        clock::dispatch(self, pending)
    }
}

#[cfg(test)]
mod tests {
    use super::Fields;

    #[test]
    fn checked_cost_keeps_both_limbs() {
        use super::{Transfers, WeightedCost};
        let largest = WeightedCost {
            low: u128::MAX,
            high: u128::MAX,
        };
        let one = WeightedCost { low: 1, high: 0 };
        assert!(largest.checked_sum(&one).is_none());
        assert!(largest.checked_sum(&largest).is_none());
        let mut a = Transfers::single(u128::MAX, 1);
        let b = Transfers::single(7, u128::MAX);
        let c = a.checked_sum(&b).unwrap();
        assert_eq!((c.sent.high, c.sent.low), (1, 6));
        assert_eq!((c.received.high, c.received.low), (1, 0));
        a.received = largest;
        assert!(b.checked_sum(&a).is_none());
    }

    #[test]
    fn structural_size_includes_ragged_paths_and_bad_prefixes() {
        let mut f = Fields::from_bytes(&[0; 5682]).unwrap();
        assert_eq!(f.payload_size(), Some(5682));
        let p = &mut f.body.proof;
        p.first_path.rows[2].resize(9, [0; 4]);
        p.first_path.masks.resize(5, [0; 16]);
        p.first_path.paths = vec![vec![], vec![[1; 64]; 11], vec![[2; 64]; 7]];
        p.first_path.mask_path.resize(2, [3; 64]);
        p.second_path.blocks.resize(3, [[0; 4]; 8]);
        p.third_path.path.resize(4, [0; 64]);
        p.last.opening.blocks.resize(6, [[0; 4]; 2]);
        let n = f.to_bytes().unwrap().len();
        assert_eq!(f.payload_size(), Some(n));
        f.prefix = vec![255; 70];
        assert!(f.to_bytes().is_none());
        assert_eq!(f.payload_size(), Some(n + 70));
    }
}
