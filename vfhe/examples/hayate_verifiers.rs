//! Concrete verification entry points used by the source correspondence checks.
//! Build as an example so the feature set and lockfile are shared with
//! native_whir_pbs_benchmark. No prover or proof generator is involved.

use algebra::{Goldilocks as F, GoldilocksExtension6 as E};
use pcs::{
    classical_profile::ProfileParameters,
    matrix_weighted::whir,
    utils::hash::{Digest512 as D, Shake256Hash as H},
};
use snarks::packed_pbs::{Error, Statement, canonical::classical::*};
type P = whir::Parameters<F, E>;
type B = ProfileParameters<P>;
type Setup = VerifierSetup<D>;
type Single = whir::Proof<F, E, D>;
type Multi = whir::MultiRootProof<F, E, D>;
type Direct = VirtualGkrProof<F, E, Single, Single, Multi, D>;

pub fn direct(
    bundle: &B,
    setup: &Setup,
    s: &Statement<'_, F>,
    proof: &Direct,
) -> Result<(), Error> {
    verify_v16_with_hash::<F, E, H, P>(bundle, setup, s, proof)
}
type Batched = BatchedVirtualGkrProof<F, E, Single, Single, Multi, D>;
type Prefix = PrefixVirtualGkrProof<F, E, Single, Single, Multi, D>;
type Wired = WiredPrefixVirtualGkrProof<F, E, Single, Single, Multi, D>;

pub fn batch(
    bundle: &B,
    setup: &Setup,
    s: &[Statement<'_, F>],
    proof: &Batched,
) -> Result<(), Error> {
    verify_batch_v16_with_hash::<F, E, H, P>(bundle, setup, s, proof)
}

pub fn prefix(
    bundle: &B,
    setup: &Setup,
    s: &[Statement<'_, F>],
    proof: &Prefix,
) -> Result<(), Error> {
    verify_v17_with_hash::<F, E, H, P>(bundle, setup, s, proof)
}

pub fn wired(bundle: &B, setup: &Setup, s: &WiredProgram<F>, proof: &Wired) -> Result<(), Error> {
    verify_wired_v17_with_hash::<F, E, H, P>(bundle, setup, s, proof)
}

// Force monomorphization of the production Prepared methods as well.
// The correspondence check starts at the methods themselves.
use public_key::Prepared;

pub fn prepared_direct(
    v: &Prepared<'_>,
    s: &Statement<'_, F>,
    proof: &Direct,
) -> Result<(), Error> {
    v.verify_pq128_direct(s, proof)
}

pub fn prepared_batch(
    v: &Prepared<'_>,
    s: &[Statement<'_, F>],
    proof: &Batched,
) -> Result<(), Error> {
    v.verify_pq128_batch(s, proof)
}

pub fn prepared_prefix(
    v: &Prepared<'_>,
    s: &[Statement<'_, F>],
    proof: &Prefix,
) -> Result<(), Error> {
    v.verify_pq128_prefix(s, proof)
}

pub fn prepared_wired(v: &Prepared<'_>, s: &WiredProgram<F>, proof: &Wired) -> Result<(), Error> {
    v.verify_pq128_wired(s, proof)
}

fn main() {}
