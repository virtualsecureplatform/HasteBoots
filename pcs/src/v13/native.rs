//! Public inputs and grouped commitments of the registered Goldilocks profile.

use super::kernel::{self, Backend, Binding, Domain, Section, Tree};
use crate::utils::hash::Digest512;
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};

/// Two LWE inputs. Layout is left mask, left body, right mask, right body.
#[derive(Clone, Debug)]
pub struct Pair(kernel::Inputs);

impl Pair {
    /// Require a canonical field representative for each public word.
    pub fn new(words: [u64; 1458]) -> Option<Self> {
        kernel::canonical(&words).then_some(Self(words))
    }

    /// The two 729-word ciphertexts in registration order.
    pub fn words(&self) -> &[u64; 1458] {
        &self.0
    }
}

/// A typed request. The backend owns the verification key and profile.
pub struct Submission<Q> {
    /// The inputs claimed by this request.
    pub inputs: Pair,
    /// Claimed output and proof supplied to the verifier.
    pub payload: Q,
}

/// Tree roots before binding to public group positions.
pub struct SessionRoots {
    /// Twenty-three witness tables.
    pub witness: Digest512,
    /// Two flag tables.
    pub flags: Digest512,
    /// Fifteen switching coefficient tables.
    pub coefficients: Digest512,
    /// Twelve borrow tables.
    pub borrows: Digest512,
}

/// Packet released by a successful registration.
pub struct Packet {
    /// Reusable blind rotation key commitments.
    pub blind: [Digest512; 16],
    /// Reusable switching key commitments.
    pub switch: [Digest512; 13],
    /// Registered blind rotation sources.
    pub rotation: [Digest512; 18],
    /// Registered switching sources.
    pub switching: [Digest512; 25],
    /// Honest plan in the original table order.
    pub plan: [Digest512; 23],
}

/// Parameter digests from the Protocol 13 profile.
#[derive(Clone, Copy)]
pub struct Contexts {
    /// LiftWHIR at 21 variables.
    pub lift: Digest512,
    /// Plain WHIR at 11 variables.
    pub plain: Digest512,
}

impl Contexts {
    fn group<const N: usize>(
        &self,
        domain: &Shake256,
        section: fn() -> Section,
        root: impl Fn(Tree) -> Digest512,
    ) -> [Digest512; N] {
        std::array::from_fn(|i| {
            let mut h = domain.clone();
            let (ctx, tree, slot, count) =
                match kernel::binding(section(), i as u32).expect("fixed v13 section length") {
                    Binding::Lift(k, len, tag, slot, count) => {
                        h.update(&len);
                        h.update(&tag);
                        (self.lift, root(k), slot, count)
                    }
                    Binding::Plain(k, len, tag, slot, count) => {
                        h.update(&len);
                        h.update(&tag);
                        (self.plain, root(k), slot, count)
                    }
                };
            h.update(&ctx.0);
            h.update(&tree.0);
            h.update(&slot);
            h.update(&count);
            let mut digest = Digest512::default();
            h.finalize_xof().read(&mut digest.0);
            digest
        })
    }
}

/// The remaining table construction and verification boundary. Every fresh
/// oracle message must start from a clone of the supplied prefixed state.
pub trait Tables<Q> {
    /// Derive the four joint trees on the registration tape.
    fn roots(&self, setup: &Shake256, inputs: &Pair) -> SessionRoots;
    /// Use the registered pair and the packet on the online tape.
    fn verify(&self, online: &Shake256, inputs: &Pair, packet: &Packet, payload: &Q) -> bool;
}

/// Instantiates the registry with canonical inputs and the concrete group schedule.
pub struct Registered<T> {
    tables: T,
    contexts: Contexts,
    blind: [Digest512; 16],
    switch: [Digest512; 13],
}

impl<T> Registered<T> {
    /// Supply trusted unslotted tree roots computed in the key domain.
    pub fn new(tables: T, contexts: Contexts, blind: Digest512, switch: Digest512) -> Self {
        let key = Domain::Key.shake();
        let roots = |k| match k {
            Tree::Blind => blind,
            Tree::Switch => switch,
            _ => unreachable!("key section"),
        };
        Self {
            tables,
            contexts,
            blind: contexts.group(&key, || Section::Blind, roots),
            switch: contexts.group(&key, || Section::Switch, roots),
        }
    }
}

impl<T: Tables<Q>, Q> Backend<Pair, Packet, Submission<Q>> for Registered<T> {
    fn packet(&self, domain: Domain, inputs: &Pair) -> Packet {
        let setup = domain.shake();
        let roots = self.tables.roots(&setup, inputs);
        let tree = |k| match k {
            Tree::Witness => roots.witness,
            Tree::Flags => roots.flags,
            Tree::Coefficients => roots.coefficients,
            Tree::Borrows => roots.borrows,
            _ => unreachable!("registration section"),
        };
        let plan: [Digest512; 23] = self.contexts.group(&setup, || Section::Plan, tree);
        Packet {
            blind: self.blind,
            switch: self.switch,
            rotation: self.contexts.group(&setup, || Section::Rotation, tree),
            switching: self.contexts.group(&setup, || Section::Switching, tree),
            plan,
        }
    }

    fn matches_pair(&self, inputs: &Pair, request: &Submission<Q>) -> bool {
        kernel::same_inputs(&inputs.0, &request.inputs.0)
    }

    fn verify(
        &self,
        domain: Domain,
        inputs: &Pair,
        packet: &Packet,
        request: &Submission<Q>,
    ) -> bool {
        self.tables
            .verify(&domain.shake(), inputs, packet, &request.payload)
    }
}
