//! Projected-code primitives shared with the standalone opening experiment.
//! The two include files preserve that example's original module paths.
use crate as pcs;
use crate::{
    utils::{
        hash::{Digest512, Hash, Shake256Hash as H},
        merkle_tree::{MerkleMultiProof, MerkleTree},
    },
    whir::{Parameters, fft_bit_reversed_ntt},
};
use algebra::{AbstractExtensionField, Field, Goldilocks as F, GoldilocksExtension6};
use num_traits::{One, Zero};
use rand::{SeedableRng, rngs::StdRng};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};

include!("code.rs");
include!("recursive.rs");

mod columns;
pub(crate) mod joint;
mod linear;
#[cfg(feature = "hash-audit")]
mod receipt;
mod setup;
mod sparse;
mod weights;
use linear::*;
use weights::Prepared;
