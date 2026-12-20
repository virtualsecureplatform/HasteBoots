//! Prepayment, one-time installation and permanent closure for the
//! public interface. Operations here do not perform local proving.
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
