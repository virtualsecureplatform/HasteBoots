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
    log: Option<Transfers>,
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

/// Evidence from one measured invocation or a sequence of resumptions.
/// The report has no effect on the registry balance or later admissions.
pub struct Measurement {
    ticks: clock::Ticks,
    decoded: u128,
    prepaid: u128,
    payload: Option<Transfers>,
}

pub(crate) fn empty() -> Measurement {
    Measurement {
        ticks: clock::Ticks {
            steps: 0,
            keys: 0,
            calls: 0,
        },
        decoded: 0,
        prepaid: 0,
        payload: Some(Transfers::single(0, 0)),
    }
}

impl Measurement {
    /// Executed local steps, key callbacks and contacts, including denial.
    pub fn ticks(&self) -> &clock::Ticks {
        &self.ticks
    }

    /// All instruction decodes, including terminal halt checks. An empty
    /// fuel allowance does not decode an instruction.
    pub fn decoded(&self) -> u128 {
        self.decoded
    }

    /// The observed drop in the remote service balance.
    pub fn prepaid(&self) -> u128 {
        self.prepaid
    }

    /// Payload totals, absent if a typed encoding exceeded usize.
    pub fn payload(&self) -> &Option<Transfers> {
        &self.payload
    }

    /// Combine adjacent segments from one session. Each observed Halt
    /// remains a decode, even if the driver is run again after halting.
    /// Returns None on counter overflow. A missing structural size leaves
    /// the combined payload unavailable.
    pub fn checked_sum(&self, next: &Self) -> Option<Self> {
        let Some(ticks) = self.ticks.checked_sum(&next.ticks) else {
            return None;
        };
        let Some(decoded) = self.decoded.checked_add(next.decoded) else {
            return None;
        };
        let Some(prepaid) = self.prepaid.checked_add(next.prepaid) else {
            return None;
        };
        let payload = match (&self.payload, &next.payload) {
            (Some(a), Some(b)) => {
                let Some(sum) = a.checked_sum(b) else {
                    return None;
                };
                Some(sum)
            }
            _ => None,
        };
        Some(Self {
            ticks,
            decoded,
            prepaid,
            payload,
        })
    }

    /// Charge each instruction decode, admission credit, advice byte and
    /// payload byte once. Supply other work such as preprocessing or the
    /// computation inside callbacks explicitly. When resuming, combine
    /// measurements first and include the advice and extra costs once.
    ///
    /// A missing structural size produces None. This logical report does
    /// not price the internal service algorithms or measure elapsed time.
    pub fn program_cost(&self, advice: &[u8], additional: u128) -> Option<WeightedCost> {
        let Some(payload) = &self.payload else {
            return None;
        };
        let Some(volume) = payload.sent.checked_sum(&payload.received) else {
            return None;
        };
        let charge =
            super::resources::controller_cost(self.decoded, self.prepaid, advice, additional);
        volume.checked_sum(&charge)
    }
}

/// A weighted quote for a measured, capped session. The program's admission
/// credits are a separate logical budget, so they are absent from this sum.
pub struct SessionCost {
    /// One unit per decode, byte of advice or transfer, plus external work.
    pub controller: WeightedCost,
    /// The selected internal operation allowances at the given weights.
    pub service: WeightedCost,
    /// Controller plus service, including only one key setup.
    pub total: WeightedCost,
}

impl Measurement {
    /// Combine all segments first and take one final resource snapshot from
    /// the same service. This checks equal credit consumption, which by itself
    /// cannot authenticate the origin of either input. Returns None on a
    /// mismatch, unavailable payload length or arithmetic overflow.
    ///
    /// Supply the cost of external work such as preprocessing and callbacks
    /// once. Choose non-overlapping service weights in the same units. This
    /// reports logical work, with no conversion to cycles or elapsed time.
    pub fn session_cost(
        &self,
        snapshot: &super::resources::CappedResources,
        weights: &super::resources::ResourceWeights,
        advice: &[u8],
        additional: u128,
    ) -> Option<SessionCost> {
        if self.prepaid != snapshot.remote.prepaid {
            return None;
        }
        let Some(payload) = &self.payload else {
            return None;
        };
        let Some(volume) = payload.sent.checked_sum(&payload.received) else {
            return None;
        };
        let local = super::resources::controller_cost(self.decoded, 0, advice, additional);
        let Some(controller) = volume.checked_sum(&local) else {
            return None;
        };
        let service = snapshot.weighted_cost(weights);
        let Some(total) = controller.checked_sum(&service) else {
            return None;
        };
        Some(SessionCost {
            controller,
            service,
            total,
        })
    }
}

// Every executed instruction uses one unit of fuel. With a returned state
// and unused fuel the driver must have observed Halt. A denial has already
// been counted as a contact. Remote operations can only decrease credit.
fn finish(
    before: u128,
    after: u128,
    fuel: u128,
    returned: bool,
    ticks: clock::Ticks,
    payload: Option<Transfers>,
) -> Measurement {
    let steps = ticks.steps + ticks.keys + ticks.calls;
    let decoded = if returned && steps < fuel {
        steps + 1
    } else {
        steps
    };
    Measurement {
        ticks,
        decoded,
        prepaid: before - after,
        payload,
    }
}

/// Keep the final port explicit for the extracted transition. In the
/// native adapter it contains only reborrows of the same live owners.
pub(crate) fn measure<C, P, O, S, Q, T>(
    mut port: Port<C, P, O>,
    state: S,
    fuel: u128,
) -> ((Option<S>, Measurement), Port<C, P, O>)
where
    C: Storage,
    P: Source<C>,
    O: Oracle,
    S: clock::Machine<Q, clock::Request<T>>,
    Q: Inspect<C::Key, S>,
    T: Resume<S, C::Packet>,
{
    let before = port.remaining();
    let mut meter = Meter::new(port);
    let (answer, ticks) = clock::run(&mut meter, state, fuel);
    let after = meter.inner.remaining();
    let report = finish(before, after, fuel, answer.is_some(), ticks, meter.log);
    ((answer, report), meter.inner)
}

#[cfg(test)]
mod tests {
    use super::Fields;

    #[test]
    fn session_quote_replaces_credit_with_one_service_reservation() {
        use super::{Transfers, clock::Ticks, finish};
        use crate::v13::kernel::{resources, retry::RetryLimit, work::ServiceWork};

        let mut counters = ServiceWork::new();
        counters.registrations = 1;
        counters.installations = 1;
        let policy = Some(RetryLimit::new(1, 2));
        let mut report = resources::collect(1, &policy, &counters).unwrap();
        let prices = resources::ResourceWeights {
            slot: 5,
            attempt: 3,
            ..Default::default()
        };
        let observed = |payload| {
            finish(
                2,
                0,
                2,
                true,
                Ticks {
                    steps: 0,
                    keys: 0,
                    calls: 1,
                },
                payload,
            )
        };
        let bill = observed(Some(Transfers::single(u128::MAX, 9)));
        let quote = |m: &super::Measurement, r: &resources::CappedResources| {
            m.session_cost(r, &prices, b"key", 7)
        };
        let cost = quote(&bill, &report).unwrap();
        let reserve = 5 + 3 * report.private.attempts;
        assert_eq!((cost.controller.high, cost.controller.low), (1, 20));
        assert_eq!((cost.service.high, cost.service.low), (0, reserve));
        assert_eq!((cost.total.high, cost.total.low), (1, 20 + reserve));
        assert!(quote(&observed(None), &report).is_none());
        report.remote.prepaid += 1;
        assert!(quote(&bill, &report).is_none());
    }

    #[test]
    fn measured_cost_separates_transfers_controller_and_external_work() {
        use super::{Transfers, clock::Ticks, finish};
        let single = |traffic| {
            finish(
                10,
                0,
                3,
                true,
                Ticks {
                    steps: 0,
                    keys: 1,
                    calls: 1,
                },
                traffic,
            )
        };
        let a = single(Some(Transfers::single(11, 17)));
        let b = single(Some(Transfers::single(u128::MAX, u128::MAX)));
        let c = a.checked_sum(&b).unwrap();
        let charge = c.program_cost(b"init", u128::MAX).unwrap();
        assert_eq!((charge.high, charge.low), (3, 6 + 20 + 4 + 11 + 17 - 3));
        let missing = single(None);
        assert!(
            a.checked_sum(&missing)
                .unwrap()
                .program_cost(&[], 0)
                .is_none()
        );
        assert!(
            missing
                .checked_sum(&a)
                .unwrap()
                .program_cost(&[], 0)
                .is_none()
        );
        let full = finish(
            u128::MAX,
            0,
            u128::MAX,
            false,
            Ticks {
                steps: u128::MAX - 1,
                keys: 0,
                calls: 1,
            },
            Some(Transfers::single(0, 0)),
        );
        assert!(full.checked_sum(&a).is_none());
    }

    #[test]
    fn only_a_return_with_spare_fuel_counts_a_halt() {
        use super::{Transfers, clock::Ticks, finish};
        let count = |fuel, returned, steps, keys, calls| {
            let ticks = Ticks { steps, keys, calls };
            let bill = finish(31, 5, fuel, returned, ticks, Some(Transfers::single(0, 0)));
            assert_eq!(bill.prepaid(), 26);
            assert_eq!(bill.ticks().calls, calls);
            assert!(bill.payload().is_some());
            bill.decoded()
        };
        assert_eq!(count(0, true, 0, 0, 0), 0);
        assert_eq!(count(1, true, 0, 0, 0), 1);
        assert_eq!(count(10, false, 1, 1, 1), 3);
        assert_eq!(count(10, true, 1, 1, 1), 4);
        assert_eq!(count(3, true, 1, 1, 1), 3);
        assert_eq!(count(u128::MAX, true, u128::MAX - 1, 0, 0), u128::MAX);
        assert_eq!(count(u128::MAX, true, u128::MAX - 1, 1, 0), u128::MAX);
    }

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

    #[test]
    fn batch_prices_charge_received_work_once_across_resumption() {
        use super::super::batch_price::{program, reserve};
        use super::{Transfers, empty};
        let mut a = empty();
        a.decoded = 1;
        a.payload = Some(Transfers::single(42, 9));
        let mut b = empty();
        b.decoded = 2;
        b.payload = Some(Transfers::single(2, 41));
        let x = reserve(&a).unwrap();
        let y = reserve(&b).unwrap();
        let sum = reserve(&a.checked_sum(&b).unwrap()).unwrap();
        assert_eq!(sum.high, 0);
        assert_eq!(sum.low, 3 * 13122 + 3 * 50);
        assert_eq!(sum.low, x.low + y.low);

        a.decoded = u128::MAX;
        a.payload = Some(Transfers::single(0, u128::MAX));
        let full = reserve(&a).unwrap();
        assert_eq!((full.high, full.low), (13124, u128::MAX - 13124));
        let cost = program(&a, b"abc").unwrap();
        assert_eq!((cost.high, cost.low), (13126, u128::MAX - 13123));
        a.payload = None;
        assert!(reserve(&a).is_none());
        assert!(program(&a, b"").is_none());
    }
}
