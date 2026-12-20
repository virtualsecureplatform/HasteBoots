//! Registry-wide retry accounting. Keep the original allowance separate
//! from the remaining tickets, including across failed local proofs.
use super::Salt;
use super::control::{Account, Capped, Installer, prepare};
use super::mining::MiningWork;
use super::work::{OracleWork, PrivateWork, ServiceWork, TransformWork, WorkBound};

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

/// Allocate the verifier cache and optional retry flags at the same width.
pub(crate) fn initialize<V>(
    count: usize,
    retries: Option<u64>,
) -> (Vec<Option<V>>, Option<RetryLimit>) {
    let policy = match retries {
        None => None,
        Some(cap) => Some(RetryLimit::new(count, cap)),
    };
    (super::control::vacant(count), policy)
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

/// Check the optional bank width before spending a ticket or touching
/// any verifier. A single shared stream is available to every slot.
pub(crate) fn invoke<P, D, Q, V, T: Installer<P, D, Q, V>>(
    account: &Account,
    slots: &[Option<(P, Salt, D)>],
    entries: &mut [Option<V>],
    index: usize,
    policy: &mut Option<RetryLimit>,
    streams: Option<usize>,
    inner: T,
) -> (Option<Q>, T) {
    if let Some(count) = streams
        && index >= count
    {
        return (None, inner);
    }
    install(account, slots, entries, index, policy, inner)
}

// Public reports deliberately read only the initial limit and public counters.
pub(crate) fn capped_work(
    policy: &Option<RetryLimit>,
    counters: &ServiceWork,
) -> Option<(PrivateWork, TransformWork)> {
    let Some(cap) = allowance(policy) else {
        return None;
    };
    Some((counters.private_bound(cap), counters.transform_bound(cap)))
}

pub(crate) fn capped_mining_work(
    policy: &Option<RetryLimit>,
    counters: &ServiceWork,
) -> Option<MiningWork> {
    let Some(cap) = allowance(policy) else {
        return None;
    };
    Some(counters.mining_bound(cap))
}

pub(crate) fn capped_oracle_work(
    policy: &Option<RetryLimit>,
    counters: &ServiceWork,
) -> Option<OracleWork> {
    let Some(cap) = allowance(policy) else {
        return None;
    };
    Some(counters.oracle_bound(cap))
}

pub(crate) fn capped_work_bound(
    policy: &Option<RetryLimit>,
    counters: &ServiceWork,
) -> Option<WorkBound> {
    let Some(cap) = allowance(policy) else {
        return None;
    };
    Some(counters.capped_bound(cap))
}
