//! Registered Virtual-NTT public frames. The fixed bytes are emitted by
//! V13PublicFixture.lean from WhirConcreteV13Profile on each service audit.

use super::kernel;
use super::native::{ClaimedOutput, Packet, Pair};

const LEAD: &[u8; 981] = include_bytes!("lead.bin");
const MIDDLE: &[u8; 144] = include_bytes!("middle.bin");
const ROLES: &[u8; 1089] = include_bytes!("roles.bin");

impl Packet {
    /// Build the fixed-profile public prefix for this registration.
    /// The caller supplies the two halves of the final blind-rotation
    /// accumulator in coefficient order, before bias and key switching.
    /// Encoding a row does not establish that it is the correct row.
    pub fn public_frames(
        &self,
        inputs: &Pair,
        output: &ClaimedOutput,
        accumulator: &[u64; 2048],
    ) -> Option<Vec<u8>> {
        if !kernel::canonical(accumulator) {
            return None;
        }
        Some(kernel::public_bytes(
            LEAD,
            MIDDLE,
            ROLES,
            &self.blind.map(|d| d.0),
            &self.switch.map(|d| d.0),
            &self.plan.map(|d| d.0),
            inputs.words(),
            output.words(),
            accumulator,
        ))
    }
}

impl<D> super::native::RegisteredRequest<super::native::Plan<D>> {
    /// Reconstruct the expected public transcript before opening a registered
    /// record. The accumulator must be supplied by the verification context.
    /// The caller still checks the reconstructed lookup plan and commitments.
    pub fn read_registered<T, S: super::replay::Collector<usize, Vec<u8>, T>>(
        &self,
        inputs: &Pair,
        packet: &Packet,
        accumulator: &[u64; 2048],
        build: impl FnOnce(&[super::body::Hash; 4]) -> S,
    ) -> (Option<([super::body::Hash; 4], T)>, u64) {
        let limit = super::replay::replay_limit();
        let Some(public) = packet.public_frames(inputs, &self.output, accumulator) else {
            return (None, limit);
        };
        self.proof.fields.read_back(&public, limit, build)
    }
}
