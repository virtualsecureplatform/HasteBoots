//! Fixed-width commitment arrays and their order in a registration.
use super::{ForkOracle, groups};

type Hash = [u8; 64];

/// Representation adapter for the surrounding crate's digest newtype.
pub(crate) trait Digest: Sized {
    fn bytes(self) -> Hash;
    fn pack<const N: usize>(hashes: [Hash; N]) -> [Self; N];
    fn unpack<const N: usize>(digests: &[Self; N]) -> [Hash; N];
}

/// Tree roots before binding to public group positions.
pub struct SessionRoots<D> {
    /// Twenty-three witness tables.
    pub witness: D,
    /// Two flag tables.
    pub flags: D,
    /// Fifteen switching coefficient tables.
    pub coefficients: D,
    /// Twelve borrow tables.
    pub borrows: D,
}

/// Packet released by a successful registration.
pub struct Packet<D> {
    /// Reusable blind rotation key commitments.
    pub blind: [D; 16],
    /// Reusable switching key commitments.
    pub switch: [D; 13],
    /// Registered blind rotation sources.
    pub rotation: [D; 18],
    /// Registered switching sources.
    pub switching: [D; 25],
    /// Honest plan in the original table order.
    pub plan: [D; 23],
}

/// Only public data shared across all registrations under one key.
pub(crate) struct BoundKey {
    contexts: groups::Contexts,
    groups: groups::Key,
}

pub(crate) fn bind<H: ForkOracle>(
    domain: &H,
    contexts: groups::Contexts,
    blind: Hash,
    switch: Hash,
) -> Option<BoundKey> {
    let Some(groups) = groups::key(domain, &contexts, blind, switch) else {
        return None;
    };
    Some(BoundKey { contexts, groups })
}

impl BoundKey {
    pub(crate) fn packet<H: ForkOracle, D: Digest>(
        &self,
        setup: &H,
        roots: SessionRoots<D>,
    ) -> Option<Packet<D>> {
        let Some(groups) = groups::job(
            setup,
            &self.contexts,
            roots.witness.bytes(),
            roots.flags.bytes(),
            roots.coefficients.bytes(),
            roots.borrows.bytes(),
        ) else {
            return None;
        };
        Some(Packet {
            blind: D::pack(self.groups.blind),
            switch: D::pack(self.groups.switch),
            rotation: D::pack(groups.rotation),
            switching: D::pack(groups.switching),
            plan: D::pack(groups.plan),
        })
    }
}

/// Public prefix and both grouped row selections use the same packet.
pub(crate) fn frames<D: Digest>(
    packet: &Packet<D>,
    lead: &[u8; 981],
    middle: &[u8; 144],
    roles: &[u8; 1089],
    inputs: &super::retained::Pair,
    output: &super::retained::ClaimedOutput,
    accumulator: &[u64; 2048],
) -> Option<Vec<u8>> {
    if !super::canonical(accumulator) {
        return None;
    }
    Some(super::public_bytes(
        lead,
        middle,
        roles,
        &D::unpack(&packet.blind),
        &D::unpack(&packet.switch),
        &D::unpack(&packet.plan),
        inputs.words(),
        output.words(),
        accumulator,
    ))
}

pub(crate) fn layouts<D: Digest>(
    packet: &Packet<D>,
) -> (([usize; 18], usize), ([usize; 25], usize)) {
    let rotation = super::root_layout(&D::unpack(&packet.rotation));
    let switching = super::root_layout(&D::unpack(&packet.switching));
    (rotation, switching)
}
