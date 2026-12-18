//! Registered Virtual-NTT public frames. The fixed bytes are emitted by
//! V13PublicFixture.lean from WhirConcreteV13Profile on each service audit.

use super::batch::Writer;
use super::kernel;
use super::native::{ClaimedOutput, Packet, Pair};
use crate::utils::hash::Digest512;

const FRONT: &[u8] = include_bytes!("front.bin");
const CONTEXTS: &[u8; 19 * 64] = include_bytes!("contexts.bin");
const DOMAIN: &[u8] = b"HasteBoots complete classical-profile binary NAND PBS v13 LogUp-GKR";

fn roots(w: &mut Writer, entries: &[Digest512]) {
    w.number(entries.len() as u64);
    for digest in entries {
        w.0.extend_from_slice(&digest.0);
    }
}

fn ciphertext(w: &mut Writer, words: &[u64]) {
    w.words(&words[..728]);
    w.0.extend_from_slice(&words[728].to_le_bytes());
}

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
        let mut w = Writer(Vec::with_capacity(39437));
        w.0.extend_from_slice(FRONT);
        w.0.push(1);
        w.0.extend_from_slice(&(DOMAIN.len() as u64).to_le_bytes());
        w.0.extend_from_slice(DOMAIN);
        let length_pos = w.0.len();
        w.0.extend_from_slice(&[0; 8]);
        // Protocol version, role count, then NativeGoldPbsSetupWire.Config.
        for n in [13, 4, 1024, 728, 8, 5, 1, 1] {
            w.number(n);
        }
        roots(&mut w, &self.blind);
        w.0.extend_from_slice(&CONTEXTS[..64]);
        for n in [1024, 728, 8, 1024, 728, 5, 1] {
            w.number(n);
        }
        w.0.extend_from_slice(&CONTEXTS[64..128]);
        roots(&mut w, &self.switch);
        w.number(17);
        w.0.extend_from_slice(&CONTEXTS[128..]);
        ciphertext(&mut w, &inputs.words()[..729]);
        ciphertext(&mut w, &inputs.words()[729..]);
        ciphertext(&mut w, output.words());
        // WhirDynamicLocal.roots orders inputs before accumulator commitments.
        roots(&mut w, &self.plan[..17]);
        roots(&mut w, &self.plan[21..]);
        roots(&mut w, &self.plan[17..21]);
        w.words(accumulator);
        let len = (w.0.len() - length_pos - 8) as u64;
        w.0[length_pos..length_pos + 8].copy_from_slice(&len.to_le_bytes());
        Some(w.0)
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
