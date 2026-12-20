//! Registry-wide retry accounting. Keep the original allowance separate
//! from the remaining tickets, including across failed local proofs.
use super::Salt;
use super::control::{Account, Capped, Installer, prepare};

pub(crate) struct RetryLimit {
    cap: u64,
    remaining: u64,
    used: Vec<bool>,
}

impl RetryLimit {
    pub(crate) fn new(slots: usize, cap: u64) -> Self {
        Self {
            cap,
            remaining: cap,
            used: vec![false; slots],
        }
    }
}

pub(crate) fn allowance(policy: &Option<RetryLimit>) -> Option<u64> {
    match policy {
        None => None,
        Some(limit) => Some(limit.cap),
    }
}

/// Move the flags without allocating or copying. An unwind leaves an
/// empty vector in the registry, preventing further local attempts.
/// Return the installer with its updated private stream on every path.
pub(crate) fn install<P, D, Q, V, T: Installer<P, D, Q, V>>(
    account: &Account,
    slots: &[Option<(P, Salt, D)>],
    entries: &mut [Option<V>],
    index: usize,
    policy: &mut Option<RetryLimit>,
    mut inner: T,
) -> (Option<Q>, T) {
    let Some(limit) = policy else {
        let result = prepare(account, slots, entries, index, &mut inner);
        return (result, inner);
    };
    let mut capped = Capped {
        used: core::mem::replace(&mut limit.used, Vec::new()),
        retries: limit.remaining,
        inner,
    };
    let result = prepare(account, slots, entries, index, &mut capped);
    limit.used = capped.used;
    limit.remaining = capped.retries;
    (result, capped.inner)
}
