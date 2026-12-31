//! Typed verifier roots for the projected PBS source correspondence checks.
//! Keep the proof types and hash suite identical to the projected benchmark.

use algebra::{Goldilocks as F, GoldilocksExtension6 as E};
use pcs::{
    classical_profile::ProfileParameters,
    matrix_weighted::whir::projected::{Parameters, Proof},
    utils::hash::{Digest512 as D, Shake256Hash as H},
};
use snarks::packed_pbs::{Error, Statement, canonical::classical::*};

type Bundle = ProfileParameters<Parameters>;
type Setup = VerifierSetup<D>;
type Direct = VirtualGkrProof<F, E, Proof, Proof, Proof, D>;
type Batched = BatchedVirtualGkrProof<F, E, Proof, Proof, Proof, D>;
type Prefix = PrefixVirtualGkrProof<F, E, Proof, Proof, Proof, D>;
type Wired = WiredPrefixVirtualGkrProof<F, E, Proof, Proof, Proof, D>;

pub fn direct(
    bundle: &Bundle,
    setup: &Setup,
    s: &Statement<'_, F>,
    proof: &Direct,
) -> Result<(), Error> {
    verify_v16_with_hash::<F, E, H, Parameters>(bundle, setup, s, proof)
}

pub fn batch(
    bundle: &Bundle,
    setup: &Setup,
    s: &[Statement<'_, F>],
    proof: &Batched,
) -> Result<(), Error> {
    verify_batch_v16_with_hash::<F, E, H, Parameters>(bundle, setup, s, proof)
}

pub fn prefix(
    bundle: &Bundle,
    setup: &Setup,
    s: &[Statement<'_, F>],
    proof: &Prefix,
) -> Result<(), Error> {
    verify_v17_with_hash::<F, E, H, Parameters>(bundle, setup, s, proof)
}

pub fn wired(
    bundle: &Bundle,
    setup: &Setup,
    s: &WiredProgram<F>,
    proof: &Wired,
) -> Result<(), Error> {
    verify_wired_v17_with_hash::<F, E, H, Parameters>(bundle, setup, s, proof)
}

fn main() {}
