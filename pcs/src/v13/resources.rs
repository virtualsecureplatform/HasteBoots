//! One snapshot of the public bounds for the retry-limited service.
use super::mining::MiningWork;
use super::retry::{RetryLimit, allowance};
use super::work::{
    NativeNttWork, OracleWork, PrivateWork, RemoteWork, ServiceWork, TransformWork, WorkBound,
};

/// Public bounds through the current service counters, with the initial
/// retry allowance. The narrower reports overlap and must not be summed.
pub struct CappedResources {
    /// Configured width of each table and of the retry flags.
    pub slots: usize,
    /// Paid client operations, prepaid credits and raw transfer.
    pub remote: RemoteWork,
    /// Local sampling, including unsuccessful attempts.
    pub private: PrivateWork,
    /// PBS and row encoders, including key setup.
    pub transforms: TransformWork,
    /// Native table operations for the NTTs in `transforms`.
    pub native: NativeNttWork,
    /// Nonce searches included in `oracles`.
    pub mining: MiningWork,
    /// Local oracle work included in `total`.
    pub oracles: OracleWork,
    /// Session-wide logical oracle work, local proof payloads and salts.
    pub total: WorkBound,
}

pub(crate) fn collect(
    slots: usize,
    policy: &Option<RetryLimit>,
    counters: &ServiceWork,
) -> Option<CappedResources> {
    let Some(cap) = allowance(policy) else {
        return None;
    };
    let transforms = counters.transform_bound(cap);
    let Some(native) = transforms.native_ntt_work() else {
        return None;
    };
    Some(CappedResources {
        slots,
        remote: counters.remote(),
        private: counters.private_bound(cap),
        transforms,
        native,
        mining: counters.mining_bound(cap),
        oracles: counters.oracle_bound(cap),
        total: counters.capped_bound(cap),
    })
}
