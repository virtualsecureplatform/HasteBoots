#![cfg_attr(docsrs, feature(doc_auto_cfg))]
#![deny(missing_docs)]

//! Define arithmetic operations.
#[cfg(feature = "concrete-ntt")]
mod baby_bear;

#[cfg(feature = "concrete-ntt")]
mod goldilocks;

mod decompose_basis;
mod error;
mod extension;
mod field;
mod polynomial;
mod primitive;
mod random;

pub mod derive;
pub mod matrix_weighted;
pub mod modulus;
pub mod reduce;
pub mod transformation;
pub mod utils;

#[cfg(feature = "concrete-ntt")]
pub use baby_bear::{BabyBear, BabyBearExetension, BabyBearExtension5, BabyBearExtension6, BabyBearExtension8};

#[cfg(feature = "concrete-ntt")]
pub use goldilocks::{
    Goldilocks, GoldilocksExtension, GoldilocksExtension3, GoldilocksExtension4,
    GoldilocksExtension5, GoldilocksExtension6,
};

pub use decompose_basis::Basis;
pub use error::AlgebraError;
pub use extension::*;
pub use field::{DecomposableField, FheField, Field, NTTField, PrimeField, canonicalize_chunk};
pub use polynomial::multivariate::{
    DenseMultilinearExtension, ListOfProductsOfPolynomials, MultilinearExtension, PolynomialInfo,
    SparsePolynomial,
};
pub use polynomial::univariate::{
    NTTPolynomial, Polynomial, ntt_add_mul_assign, ntt_add_mul_assign_fast, ntt_add_mul_inplace,
    ntt_mul_assign_fast,
};
pub use primitive::{
    AsCast, AsFrom, AsInto, Bits, Integer, UnsignedInteger, Widening, WrappingOps, div_ceil,
};
pub use random::{
    FieldBinarySampler, FieldDiscreteGaussianSampler, FieldTernarySampler, FieldUniformSampler,
};
pub use reduce::ModulusConfig;

/// Exact integer rounding for modulus switching.
pub mod modulus_switching;
