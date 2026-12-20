//! Logical work of the standard measured batch client. Compute a reserve
//! from the cumulative receipt so that a fuel split never repeats charges.
//! These units do not model allocation, hardware cycles or outside observers.

use super::{
    resources::{CappedResources, ResourceWeights, WeightedCost},
    traffic::{Measurement, SessionCost},
};

// One pair parse (1458 little-endian u64s) and one canonicality pass per
// decode, even for an invalid record that never reaches the service.
// Three linear allowances for each byte received cover structural length
// inspection, prefix framing and writing a prepared proof. Each prepared
// proof is consumed at most once. No proof is copied across suspensions.
pub(crate) fn reserve(receipt: &Measurement) -> Option<WeightedCost> {
    let Some(payload) = receipt.payload() else {
        return None;
    };
    let mut fixed = WeightedCost { low: 0, high: 0 };
    fixed.add(receipt.decoded(), 13122);
    let Some(one) = fixed.checked_sum(&payload.received) else {
        return None;
    };
    let Some(two) = one.checked_sum(&payload.received) else {
        return None;
    };
    two.checked_sum(&payload.received)
}

pub(crate) fn program(receipt: &Measurement, pairs: &[u8]) -> Option<WeightedCost> {
    let Some(price) = receipt.program_cost(pairs, 0) else {
        return None;
    };
    let Some(extra) = reserve(receipt) else {
        return None;
    };
    price.checked_sum(&extra)
}

pub(crate) fn session(
    receipt: &Measurement,
    snapshot: &CappedResources,
    rates: &ResourceWeights,
    pairs: &[u8],
) -> Option<SessionCost> {
    let Some(base) = receipt.session_cost(snapshot, rates, pairs, 0) else {
        return None;
    };
    let Some(extra) = reserve(receipt) else {
        return None;
    };
    let Some(controller) = base.controller.checked_sum(&extra) else {
        return None;
    };
    let Some(total) = controller.checked_sum(&base.service) else {
        return None;
    };
    Some(SessionCost {
        controller,
        service: base.service,
        total,
    })
}
