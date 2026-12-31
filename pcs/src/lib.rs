//! polynomial commitment scheme

#![cfg_attr(docsrs, feature(doc_auto_cfg))]
#![deny(missing_docs)]

/// Trusted, versioned parameter descriptors for experimental classical profiles.
pub mod classical_profile;
pub mod v13;
/// Experimental base-field commitments for packed matrix-weighted queries.
pub mod matrix_weighted;
/// mulilinear polynomial commitment
pub mod multilinear;
/// Experimental streaming structured matrix-weighted Basefold primitive.
pub mod mw_basefold;
/// Experimental algebraic core for direct ordered-matrix PolyFRIM.
pub mod packed_polyfrim;
/// Experimental non-hiding ordinary PipFRI reference PCS.
pub mod pipfri;
/// Experimental authenticated rolling-batch FRI primitive for ordinary PipFRI.
pub mod rolling_fri;
/// utils, mainly used to implement linear time encodable code now
pub mod utils;
// This shares the standalone code experiment. Its other code families,
// single-opening prover and fixture loader are only used by that example.
#[cfg(feature = "projected-pbs")]
#[allow(dead_code)]
mod projected;
/// WHIR Reed-Solomon proximity testing and multilinear PCS (refs/2024-1586.pdf).
pub mod whir;
/// Relaxed Modular PCS (refs/2026-347.pdf) instantiated with joint-tree WHIR.
pub mod mod_whir;

use algebra::{AbstractExtensionField, Field, MultilinearExtension};
use helper::Transcript;
use serde::{Deserialize, Serialize};

// type Point<F, P> = <P as MultilinearExtension<F>>::Point;

/// Polymomial Commitment Scheme
pub trait PolynomialCommitmentScheme<F: Field, EF: AbstractExtensionField<F>, S> {
    /// System parameters
    type Parameters: Default + Clone + Serialize;
    /// Polynomial to commit
    type Polynomial: MultilinearExtension<F> + Serialize;
    /// Extension field polynomial to commit
    type EFPolynomial: MultilinearExtension<EF> + Serialize;
    /// Commitment
    type Commitment: Serialize + for<'de> Deserialize<'de> + Clone;
    /// Auxiliary state of the commitment, output by the `commit` phase.
    type CommitmentState;
    /// Auxiliary state of the commitment, output by the `commit` phase.
    type CommitmentStateEF;
    /// Opening Proof
    type Proof: Serialize + for<'de> Deserialize<'de>;
    /// Opening Proof for EF
    type ProofEF: Serialize + for<'de> Deserialize<'de>;
    /// Point
    type Point;

    /// The Setup phase.
    fn setup(num_vars: usize, code_spec: &S) -> Self::Parameters;

    /// The Commit phase.
    fn commit(
        pp: &Self::Parameters,
        poly: &Self::Polynomial,
    ) -> (Self::Commitment, Self::CommitmentState);

    /// The Commit phase for extension field.
    fn commit_ef(
        pp: &Self::Parameters,
        poly: &Self::EFPolynomial,
    ) -> (Self::Commitment, Self::CommitmentStateEF);

    /// The Opening phase.
    fn open(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        state: &Self::CommitmentState,
        points: &[Self::Point],
        trans: &mut Transcript<EF>,
    ) -> Self::Proof;

    /// The Opening phase for EF.
    fn open_ef(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        state: &Self::CommitmentStateEF,
        points: &[Self::Point],
        trans: &mut Transcript<EF>,
    ) -> Self::ProofEF;

    /// The batch opening phase.
    fn batch_open(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        state: &Self::CommitmentState,
        batch_points: &[Vec<Self::Point>],
        trans: &mut Transcript<EF>,
    ) -> Vec<Self::Proof>;

    /// The batch opening phase for EF.
    fn batch_open_ef(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        state: &Self::CommitmentStateEF,
        batch_points: &[Vec<Self::Point>],
        trans: &mut Transcript<EF>,
    ) -> Vec<Self::ProofEF>;

    /// The Verification phase.
    fn verify(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        points: &[Self::Point],
        eval: Self::Point,
        proof: &Self::Proof,
        trans: &mut Transcript<EF>,
    ) -> bool;

    /// The Verification phase for EF.
    fn verify_ef(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        points: &[Self::Point],
        eval: Self::Point,
        proof: &Self::ProofEF,
        trans: &mut Transcript<EF>,
    ) -> bool;

    /// The batch verification phase.
    fn batch_verify(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        batch_points: &[Vec<Self::Point>],
        evals: &[Self::Point],
        proofs: &[Self::Proof],
        trans: &mut Transcript<EF>,
    ) -> bool;

    /// The batch verification phase for EF.
    fn batch_verify_ef(
        pp: &Self::Parameters,
        commitment: &Self::Commitment,
        batch_points: &[Vec<Self::Point>],
        evals: &[Self::Point],
        proofs: &[Self::ProofEF],
        trans: &mut Transcript<EF>,
    ) -> bool;
}
