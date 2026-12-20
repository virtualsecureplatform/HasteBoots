//! Prepayment, one-time installation and permanent closure for the
//! public interface, with a separate driver for local proof attempts.
use super::work::ServiceWork;
use super::{Backend, Command, Reply, Salt, Submitted};

pub(crate) struct Account {
    pub(crate) balance: u128,
    pub(crate) stopped: bool,
    pub(crate) work: ServiceWork,
}

pub(crate) fn open(balance: u128) -> Account {
    Account {
        balance,
        stopped: false,
        work: ServiceWork::new(),
    }
}

/// Allocate the table once. Empty slots require no Clone bound on T.
pub(crate) fn vacant<T>(count: usize) -> Vec<Option<T>> {
    let mut entries = Vec::with_capacity(count);
    while entries.len() < count {
        entries.push(None);
    }
    entries
}

/// A public registry and its starting account share one constructor.
pub(crate) fn start<P, D>(count: usize, balance: u128) -> (Vec<Option<(P, Salt, D)>>, Account) {
    (vacant(count), open(balance))
}

pub(crate) trait Entropy {
    fn draw(&mut self) -> Salt;
}

pub(crate) trait Oracle {
    fn prefix(&self, message: &[u8], output: &mut [u8]);
}

pub(crate) fn query<O: Oracle>(
    oracle: &O,
    account: &mut Account,
    message: &[u8],
    output: &mut [u8],
) -> bool {
    if account.stopped {
        return false;
    }
    account.stopped = true;
    let Some(left) = super::read(account.balance) else {
        return false;
    };
    account.balance = left;
    account.work.add_read(message.len(), output.len());
    oracle.prefix(message, output);
    account.stopped = false;
    true
}

fn new_slot<P, D>(
    balance: u128,
    slots: &[Option<(P, Salt, D)>],
    index: usize,
    registering: bool,
) -> bool {
    if !registering || balance < 2 || index >= slots.len() {
        return false;
    }
    slots[index].is_none()
}

fn issue<P, D, Q, B: Backend<P, D, Q>, R: Entropy>(
    backend: &B,
    rng: &mut R,
    account: &mut Account,
    slots: &mut [Option<(P, Salt, D)>],
    index: usize,
    cmd: Command<P, Q>,
    size: Option<usize>,
) -> Option<Reply> {
    if account.stopped {
        return None;
    }
    account.stopped = true;
    let registering = matches!(cmd, Command::Register(_));
    let salt = if new_slot(account.balance, slots, index, registering) {
        rng.draw()
    } else {
        [0; 32]
    };
    let Some(reply) = super::dispatch(backend, &mut account.balance, slots, index, salt, cmd)
    else {
        return None;
    };
    if registering {
        account
            .work
            .add_registration(matches!(reply, Reply::Install));
    } else {
        account.work.add_submission(size);
    }
    account.stopped = false;
    Some(reply)
}

pub(crate) fn execute<P, D, Q, B: Backend<P, D, Q>, R: Entropy>(
    backend: &B,
    rng: &mut R,
    account: &mut Account,
    slots: &mut [Option<(P, Salt, D)>],
    index: usize,
    cmd: Command<P, Q>,
) -> Option<Reply> {
    issue(backend, rng, account, slots, index, cmd, None)
}

pub(crate) fn submit<'a, P, D, B: Backend<P, D, Submitted<'a>>, R: Entropy>(
    backend: &B,
    rng: &mut R,
    account: &mut Account,
    slots: &mut [Option<(P, Salt, D)>],
    index: usize,
    request: Submitted<'a>,
) -> Option<Reply> {
    let size = request.fields.len();
    issue(
        backend,
        rng,
        account,
        slots,
        index,
        Command::Submit(request),
        Some(size),
    )
}

/// Client-visible result. The service retains the original packet.
pub enum Response<'a, D> {
    /// Successful first registration.
    Issued(Salt, &'a D),
    /// Missing or duplicate registration.
    Invalid,
    /// Result of checking a submission on a registered slot.
    Decision(bool),
}

pub(crate) fn response<P, D>(
    slots: &[Option<(P, Salt, D)>],
    index: usize,
    reply: Reply,
) -> Option<Response<'_, D>> {
    match reply {
        Reply::Install => {
            if index >= slots.len() {
                return None;
            }
            let Some((_, salt, packet)) = &slots[index] else {
                return None;
            };
            Some(Response::Issued(*salt, packet))
        }
        Reply::Invalid => Some(Response::Invalid),
        Reply::Decision(bit) => Some(Response::Decision(bit)),
    }
}

/// Trusted local prover. All four arguments come from the selected
/// registration. Neither a request nor a verifier is supplied by a peer.
pub(crate) trait Installer<P, D, Q, V> {
    fn make(&mut self, slot: u64, pair: &P, salt: Salt, packet: &D) -> Option<(Q, V)>;
}

/// A successful installation only changes the selected verifier. Keep
/// the entry empty across a failed proof attempt, including on retry.
pub(crate) fn prepare<P, D, Q, V, T: Installer<P, D, Q, V>>(
    account: &Account,
    slots: &[Option<(P, Salt, D)>],
    entries: &mut [Option<V>],
    index: usize,
    prover: &mut T,
) -> Option<Q> {
    if account.stopped || index >= entries.len() {
        return None;
    }
    let entry = &mut entries[index];
    if entry.is_some() {
        return None;
    }
    let Some((slot, (pair, salt, packet))) = super::installed(slots, index) else {
        return None;
    };
    let Some((request, verifier)) = prover.make(slot, pair, *salt, packet) else {
        return None;
    };
    *entry = Some(verifier);
    Some(request)
}

/// The local prover owns each intermediate result and passes it once to the
/// next phase. Scratch space and the publication mode stay with the caller.
pub(crate) trait ProofStages: Sized {
    type Recorded;
    type Work;
    type Installed;
    type GateStart;
    type Gates;
    type Opened;
    type Batched;
    type Committed;
    type Shared;
    type Mixed;
    type Fold;
    type Root;
    type Evaluation;
    type Nonce;
    type Reply;
    type Shift;
    type Tail;
    type Round;
    type Mode;
    type Output;

    fn record(self) -> Option<(Self::Recorded, Self::Work)>;
    fn install(x: Self::Recorded) -> Option<Self::Installed>;
    fn begin_gate(x: Self::Installed) -> Option<Self::GateStart>;
    fn prove(x: Self::GateStart) -> Option<Self::Gates>;
    fn open(x: Self::Gates, work: Self::Work) -> Option<(Self::Opened, Self::Mode)>;
    fn batch(x: Self::Opened) -> Option<Self::Batched>;
    fn commit_mask(x: Self::Batched) -> Self::Committed;
    fn sample_eta(x: Self::Committed) -> Option<Self::Shared>;
    fn mix(x: Self::Shared) -> Option<Self::Mixed>;
    fn first_fold(x: Self::Mixed) -> Option<Self::Fold>;
    fn commit(x: Self::Fold) -> Self::Root;
    fn evaluate(x: Self::Root) -> Option<Self::Evaluation>;
    fn mine(x: Self::Evaluation) -> Option<Self::Nonce>;
    fn draw(x: Self::Nonce) -> Option<Self::Reply>;
    fn shift(x: Self::Reply) -> Option<Self::Shift>;
    fn remaining_shifts(x: Self::Shift) -> Option<Self::Tail>;
    fn finish(x: Self::Tail) -> Option<Self::Round>;
    fn emit(x: Self::Round, mode: Self::Mode) -> Option<Self::Output>;
}

#[inline]
pub(crate) fn gates<T: ProofStages>(start: T) -> Option<(T::Gates, T::Work)> {
    let Some((recorded, work)) = start.record() else {
        return None;
    };
    let Some(installed) = T::install(recorded) else {
        return None;
    };
    let Some(gate) = T::begin_gate(installed) else {
        return None;
    };
    let Some(proof) = T::prove(gate) else {
        return None;
    };
    Some((proof, work))
}

#[inline]
pub(crate) fn combine<T: ProofStages>(
    proof: T::Gates,
    work: T::Work,
) -> Option<(T::Fold, T::Mode)> {
    let Some((opened, mode)) = T::open(proof, work) else {
        return None;
    };
    let Some(batch) = T::batch(opened) else {
        return None;
    };
    let Some(eta) = T::sample_eta(T::commit_mask(batch)) else {
        return None;
    };
    let Some(mixed) = T::mix(eta) else {
        return None;
    };
    let Some(folded) = T::first_fold(mixed) else {
        return None;
    };
    Some((folded, mode))
}

#[inline]
pub(crate) fn rounds<T: ProofStages>(folded: T::Fold) -> Option<T::Round> {
    let Some(evaluation) = T::evaluate(T::commit(folded)) else {
        return None;
    };
    let Some(nonce) = T::mine(evaluation) else {
        return None;
    };
    let Some(reply) = T::draw(nonce) else {
        return None;
    };
    let Some(first) = T::shift(reply) else {
        return None;
    };
    let Some(shifts) = T::remaining_shifts(first) else {
        return None;
    };
    T::finish(shifts)
}

#[inline]
pub(crate) fn attempt<T: ProofStages>(start: T) -> Option<T::Output> {
    let Some((proof, work)) = gates(start) else {
        return None;
    };
    let Some((folded, mode)) = combine::<T>(proof, work) else {
        return None;
    };
    let Some(final_round) = rounds::<T>(folded) else {
        return None;
    };
    T::emit(final_round, mode)
}

/// Allocate and fill each field buffer on demand. Stop at the first
/// exhausted coefficient, preserving the state of the word source.
pub(crate) trait CoinSource {
    fn take<const N: usize>(&mut self) -> Option<Box<[u64; N]>>;
}

/// Keep each array length concrete at the interface with the sampler.
/// Both stage tails and both stage masks use the same allocation routine.
#[inline]
fn sample_auxiliary<S: CoinSource>(source: &mut S) -> Option<Box<[u64; 32768]>> {
    source.take()
}

#[inline]
fn sample_final_mask<S: CoinSource>(source: &mut S) -> Option<Box<[u64; 131072]>> {
    source.take()
}

#[inline]
fn sample_tail<S: CoinSource>(source: &mut S) -> Option<Box<[u64; 912]>> {
    source.take()
}

#[inline]
fn sample_rows<S: CoinSource>(source: &mut S) -> Option<Box<[u64; 5700]>> {
    source.take()
}

#[inline]
fn sample_stage_mask<S: CoinSource>(source: &mut S) -> Option<Box<MaskWords>> {
    source.take()
}

/// Field samples needed at the end of the two registered row folds.
/// The other private streams belong to the surrounding prover. Use a fresh
/// job per proof. Reuse within that proof keeps stage masking and VEIL in sync.
pub struct VeilJob {
    /// Stream zero, also used for masking the stage values.
    pub auxiliary: Box<[u64; 32768]>,
    /// Stream four, in coefficient order with four coordinates each.
    pub rotation: Box<[u64; 912]>,
    /// Stream six, in coefficient order with four coordinates each.
    pub switching: Box<[u64; 912]>,
    /// Stream seven, 25 rows of 228 base-field coefficients.
    pub rows: Box<[u64; 5700]>,
}

pub(crate) fn veil_buffers<S: CoinSource>(source: &mut S) -> Option<VeilJob> {
    let Some(auxiliary) = sample_auxiliary(source) else {
        return None;
    };
    let Some(rotation) = sample_tail(source) else {
        return None;
    };
    let Some(switching) = sample_tail(source) else {
        return None;
    };
    let Some(rows) = sample_rows(source) else {
        return None;
    };
    Some(VeilJob {
        auxiliary,
        rotation,
        switching,
        rows,
    })
}

/// Base-field coordinates of a degree-bounded registered mask.
pub(crate) type MaskWords = [u64; 1048576];

/// Private data shared by registered row folds and their masked openings.
/// Sample once per proof. Discard the entire job if any draw exhausts its budget.
pub struct MaskedJob {
    /// The same auxiliary memory and tails used to generate the stage suffixes.
    pub veil: VeilJob,
    pub(crate) rotation_mask: Box<MaskWords>,
    pub(crate) switching_mask: Box<MaskWords>,
}

pub(crate) fn masked_buffers<S: CoinSource>(source: &mut S) -> Option<MaskedJob> {
    let Some(veil) = veil_buffers(source) else {
        return None;
    };
    let Some(rotation_mask) = sample_stage_mask(source) else {
        return None;
    };
    let Some(switching_mask) = sample_stage_mask(source) else {
        return None;
    };
    Some(MaskedJob {
        veil,
        rotation_mask,
        switching_mask,
    })
}

/// All nine private field streams for one registered proof.
/// The first two arrays supply the tails after the lookup histograms.
/// The last mask has 2^15 quartic coefficients.
pub struct ProofCoins {
    /// Stream one, indexed by the absolute rotation multiplicity position.
    pub first: Box<[u64; 32768]>,
    /// Stream two, indexed by the absolute switching multiplicity position.
    pub second: Box<[u64; 32768]>,
    pub(crate) final_mask: Box<[u64; 131072]>,
    /// Stage masks, auxiliary memory and VEIL buffers for this same proof.
    pub stages: MaskedJob,
}

pub(crate) fn proof_buffers<S: CoinSource>(source: &mut S) -> Option<ProofCoins> {
    let Some(first) = sample_auxiliary(source) else {
        return None;
    };
    let Some(second) = sample_auxiliary(source) else {
        return None;
    };
    let Some(final_mask) = sample_final_mask(source) else {
        return None;
    };
    let Some(stages) = masked_buffers(source) else {
        return None;
    };
    Some(ProofCoins {
        first,
        second,
        final_mask,
        stages,
    })
}

/// A job can enter the proof stages only with a complete draw. Move all
/// buffers into the first stage and retain the advanced source on failure.
#[inline]
pub(crate) fn sampled_attempt<S: CoinSource, T>(
    source: &mut S,
    start: T,
) -> Option<<(T, ProofCoins) as ProofStages>::Output>
where
    (T, ProofCoins): ProofStages,
{
    let Some(coins) = proof_buffers(source) else {
        return None;
    };
    attempt((start, coins))
}

/// Local key operations with a separate private word stream.
pub(crate) trait ProvingKey<R, P, D, Q, V> {
    fn produce(&self, rng: &mut R, slot: u64, pair: &P, salt: Salt, packet: &D) -> Option<(Q, V)>;
}

/// Only the addressed stream advances, even on a failed proof. Use the
/// slot already authenticated by the local installation controller.
pub(crate) fn indexed<R, P, D, Q, V, K: ProvingKey<R, P, D, Q, V>>(
    key: &K,
    streams: &mut [R],
    slot: u64,
    pair: &P,
    salt: Salt,
    packet: &D,
) -> Option<(Q, V)> {
    let index = slot as usize;
    if index as u64 != slot || index >= streams.len() {
        return None;
    }
    key.produce(&mut streams[index], slot, pair, salt, packet)
}

/// Allow the first attempt on each slot independently of the shared
/// retry counter. Only the installer sees this state. The eligibility
/// checks in `prepare` run before an attempt can spend a ticket.
pub(crate) struct Capped<T> {
    pub(crate) used: Vec<bool>,
    pub(crate) retries: u64,
    pub(crate) inner: T,
}

impl<P, D, Q, V, T: Installer<P, D, Q, V>> Installer<P, D, Q, V> for Capped<T> {
    fn make(&mut self, slot: u64, pair: &P, salt: Salt, packet: &D) -> Option<(Q, V)> {
        let i = slot as usize;
        if i as u64 != slot || i >= self.used.len() {
            return None;
        }
        if self.used[i] {
            if self.retries == 0 {
                return None;
            }
            self.retries -= 1;
        } else {
            self.used[i] = true;
        }
        self.inner.make(slot, pair, salt, packet)
    }
}

/// Registry, public credit and registration entropy used by the remote API.
pub(crate) struct Client<R, P, D> {
    rng: R,
    slots: Vec<Option<(P, Salt, D)>>,
    account: Account,
}

impl<R, P, D> Client<R, P, D> {
    pub(crate) fn new(rng: R, count: usize, balance: u128) -> Self {
        let (slots, account) = start(count, balance);
        Self {
            rng,
            slots,
            account,
        }
    }

    pub(crate) fn read<O: Oracle>(
        &mut self,
        oracle: &O,
        input: &[u8],
        output: &mut [u8],
    ) -> Option<()> {
        if query(oracle, &mut self.account, input, output) {
            Some(())
        } else {
            None
        }
    }

    pub(crate) fn remaining(&self) -> u128 {
        self.account.balance
    }

    pub(crate) fn work(&self) -> &ServiceWork {
        &self.account.work
    }

    pub(crate) fn remote_work(&self) -> super::work::RemoteWork {
        self.account.work.remote()
    }

    pub(crate) fn registration(&self, index: usize) -> Option<(u64, &(P, Salt, D))> {
        if self.account.stopped {
            return None;
        }
        super::installed(&self.slots, index)
    }
}

impl<R: Entropy, P, D> Client<R, P, D> {
    pub(crate) fn execute<Q, B: Backend<P, D, Q>>(
        &mut self,
        backend: &B,
        index: usize,
        cmd: Command<P, Q>,
    ) -> Option<Response<'_, D>> {
        let Some(reply) = execute(
            backend,
            &mut self.rng,
            &mut self.account,
            &mut self.slots,
            index,
            cmd,
        ) else {
            return None;
        };
        response(&self.slots, index, reply)
    }

    pub(crate) fn submit<'a, B: Backend<P, D, Submitted<'a>>>(
        &mut self,
        backend: &B,
        index: usize,
        request: Submitted<'a>,
    ) -> Option<Response<'_, D>> {
        let Some(reply) = submit(
            backend,
            &mut self.rng,
            &mut self.account,
            &mut self.slots,
            index,
            request,
        ) else {
            return None;
        };
        response(&self.slots, index, reply)
    }
}

/// Opaque cache linked to its own retry policy. No public method accepts
/// a verifier or modifies a retry flag directly.
pub(crate) struct Prepared<V> {
    entries: Vec<Option<V>>,
    limit: Option<super::retry::RetryLimit>,
}

impl<V> Prepared<V> {
    pub(crate) fn new(count: usize, retries: Option<u64>) -> Self {
        let (entries, limit) = super::retry::initialize(count, retries);
        Self { entries, limit }
    }

    pub(crate) fn entries(&self) -> &[Option<V>] {
        &self.entries
    }

    pub(crate) fn prepare<R, P, D, Q, T: Installer<P, D, Q, V>>(
        &mut self,
        client: &Client<R, P, D>,
        index: usize,
        streams: Option<usize>,
        inner: T,
    ) -> (Option<Q>, T) {
        super::retry::invoke(
            &client.account,
            &client.slots,
            &mut self.entries,
            index,
            &mut self.limit,
            streams,
            inner,
        )
    }

    pub(crate) fn capped_work<R, P, D>(
        &self,
        client: &Client<R, P, D>,
    ) -> Option<(super::work::PrivateWork, super::work::TransformWork)> {
        super::retry::capped_work(&self.limit, client.work())
    }

    pub(crate) fn capped_mining_work<R, P, D>(
        &self,
        client: &Client<R, P, D>,
    ) -> Option<super::mining::MiningWork> {
        super::retry::capped_mining_work(&self.limit, client.work())
    }

    pub(crate) fn capped_oracle_work<R, P, D>(
        &self,
        client: &Client<R, P, D>,
    ) -> Option<super::work::OracleWork> {
        super::retry::capped_oracle_work(&self.limit, client.work())
    }

    pub(crate) fn capped_work_bound<R, P, D>(
        &self,
        client: &Client<R, P, D>,
    ) -> Option<super::work::WorkBound> {
        super::retry::capped_work_bound(&self.limit, client.work())
    }

    pub(crate) fn capped_resources<R, P, D>(
        &self,
        client: &Client<R, P, D>,
    ) -> Option<super::resources::CappedResources> {
        super::resources::collect(client.slots.len(), &self.limit, client.work())
    }
}

/// Private stream storage with a fixed slot order. A view borrows the
/// same stream slice and writes the advanced states back in place.
pub(crate) trait StreamSlice {
    type WordSource;
    fn view(&mut self) -> &mut [Self::WordSource];
}

struct Single<'a, K, R> {
    key: &'a K,
    rng: R,
}
impl<P, D, Q, V, R, K: ProvingKey<R, P, D, Q, V>> Installer<P, D, Q, V> for Single<'_, K, R> {
    fn make(&mut self, slot: u64, pair: &P, salt: Salt, packet: &D) -> Option<(Q, V)> {
        self.key.produce(&mut self.rng, slot, pair, salt, packet)
    }
}
struct Bank<'a, K, T> {
    key: &'a K,
    streams: T,
}
impl<P, D, Q, V, T: StreamSlice, K: ProvingKey<T::WordSource, P, D, Q, V>> Installer<P, D, Q, V>
    for Bank<'_, K, T>
{
    fn make(&mut self, slot: u64, pair: &P, salt: Salt, packet: &D) -> Option<(Q, V)> {
        indexed(self.key, self.streams.view(), slot, pair, salt, packet)
    }
}
impl<V> Prepared<V> {
    pub(crate) fn serial<S, P, D, Q, R, K: ProvingKey<R, P, D, Q, V>>(
        &mut self,
        client: &Client<S, P, D>,
        index: usize,
        key: &K,
        rng: R,
    ) -> (Option<Q>, R) {
        let (out, worker) = self.prepare(client, index, None, Single { key, rng });
        (out, worker.rng)
    }
    pub(crate) fn bank<S, P, D, Q, T: StreamSlice, K: ProvingKey<T::WordSource, P, D, Q, V>>(
        &mut self,
        client: &Client<S, P, D>,
        index: usize,
        key: &K,
        mut streams: T,
    ) -> (Option<Q>, T) {
        let width = streams.view().len();
        let (out, worker) = self.prepare(client, index, Some(width), Bank { key, streams });
        (out, worker.streams)
    }
}

/// Reborrow the caller's original slice, without allocating a second bank.
pub(crate) fn reborrow<R>(streams: &mut [R]) -> &mut [R] {
    streams
}

#[cfg(test)]
mod entry_tests {
    use super::*;

    struct Key(u8);
    impl ProvingKey<u8, u8, u8, u8, u8> for Key {
        fn produce(
            &self,
            depth: &mut u8,
            slot: u64,
            pair: &u8,
            salt: Salt,
            packet: &u8,
        ) -> Option<(u8, u8)> {
            assert_eq!(slot, 1);
            assert_eq!((*pair, salt, *packet), (2, [3; 32], 4));
            *depth += 1;
            (*depth == self.0).then_some((5, 6))
        }
    }

    #[test]
    fn key_entry_shares_limits_and_preserves_failed_draws() {
        let mut client = Client::new((), 2, 120);
        client.slots[1] = Some((2, [3; 32], 4));
        for cap in [None, Some(0), Some(1)] {
            let mut cache = Prepared::new(2, cap);
            let mut stream = [33, 8, 44];
            assert_eq!(cache.bank(&client, 1, &Key(9), &mut stream[..1]).0, None);
            assert_eq!(cache.bank(&client, 1, &Key(10), &mut stream[..]).0, None);
            assert_eq!(stream, [33, 9, 44]);
            assert_eq!(cache.entries(), [None, None]);
            let accepted = cap != Some(0);
            assert_eq!(
                cache.serial(&client, 1, &Key(10), 9),
                if accepted { (Some(5), 10) } else { (None, 9) }
            );
            assert_eq!(cache.bank(&client, 1, &Key(10), &mut stream[..]).0, None);
            assert_eq!(stream, [33, 9, 44]);
            assert_eq!(cache.entries(), [None, accepted.then_some(6)]);
            assert_eq!(client.remaining(), 120);
        }
    }
}
