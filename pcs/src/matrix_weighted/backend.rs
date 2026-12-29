//! Statically selected canonical packed-oracle backend boundary.
//!
//! Backend choice and parameters are trusted caller inputs, never proof metadata.
use super::{BatchOpening, Commitment, Opening, Parameters, State, masked_polyfrim};
use crate::utils::{code::RowCode, hash::Hash};
pub use crate::whir::{LiftCompactRestore, LiftCompactRowRef, LiftRowLayout};
use algebra::{
    AbstractExtensionField, NTTField, PrimeField,
    matrix_weighted::{MatrixPair, PackedTable},
};
use helper::Transcript;
use rand::{CryptoRng, Rng};
use serde::Serialize;

/// One deferred stage's matrix-weighted evaluation claims against a subset of
/// a deduplicated table registry sharing one `CanonicalPcs` parameter set.
#[derive(Clone, Debug)]
pub struct DeferredStageClaim<F: PrimeField> {
    /// Distinct indices into the deduplicated `roots` / `states` slice for this stage.
    pub table_indices: Vec<usize>,
    /// Shared ordered matrix-weighted queries for this stage.
    pub queries: Vec<Vec<MatrixPair<F>>>,
    /// Claimed responses: `values_per_table[pos][q_idx]` (length `width`) for
    /// `table_indices[pos]` at `queries[q_idx]`.
    pub values_per_table: Vec<Vec<Vec<F>>>,
    /// Optional Virtual-NTT polynomial block size `N` (`None` = direct evaluation of committed
    /// tables; `Some(N)` = evaluate `(I ⊗ NTT_N) * table` virtually by folding `NTT_N^T` into
    /// the PCS weight vector, eliminating NTT commitments and `packed_ntt` sub-proofs).
    pub ntt_poly_size: Option<usize>,
}

/// Linear OTP constraint emitted by a blinded deferred PCS opening (`z_IP = 0` full-transcript HVZK):
/// enforces `sum_{(aux_idx, coeff_ef)} coeff_ef * aux_mask[aux_idx] == rhs_ef` where each
/// extension-field scalar is represented in canonical base-field basis coordinates `[F; D]`.
#[derive(Clone, Debug)]
pub struct BlindedLinearCheck<F> {
    /// Sparse `(aux_mask_base_index, coeff_in_ext_coords)` terms.
    pub terms: Vec<(usize, Vec<F>)>,
    /// Target RHS in extension-field basis coordinates.
    pub rhs: Vec<F>,
}

/// Canonical table commitments and ordered terminal authentication.
/// Implementations must bind the complete parameter context and expected root.
pub trait CanonicalPcs<F: PrimeField, H: Hash + Send + Sync> {
    /// Private retained source state; not part of a verifier proof.
    type State;
    /// Public ordered-query authentication packet.
    type BatchProof: Serialize;
    /// Public authentication of one ordered query.
    type SingleProof: Serialize;
    /// Public authentication of one shared ordered query list across multiple commitments.
    type MultiRootProof: Serialize;
    /// Domain binding a complete trusted linear relation before fresh queries.
    const LINEAR_DOMAIN: &'static [u8];
    /// Domain binding ordered coefficient/evaluation roots and trusted NTT shape.
    const NTT_DOMAIN: &'static [u8];
    /// Context-bound polynomial relation framing for the canonical API.
    const RELATION_DOMAIN: &'static [u8];
    /// Bind accumulator geometry, public endpoints and ordered expected roots.
    const ACCUMULATOR_DOMAIN: &'static [u8];
    /// Parameter/prover/verifier failure.
    type Error: std::fmt::Display;
    /// Registry framing, selected by the trusted backend.
    const REGISTRY_DOMAIN: &'static [u8];
    /// Framing for an algebra-derived claim before later challenges.
    const CLAIM_DOMAIN: &'static [u8];
    /// Framing for the final number of claims and used canonical roots.
    const SEAL_DOMAIN: &'static [u8];
    /// Logical number of Boolean cell variables.
    fn num_vars(&self) -> usize;
    /// Original consecutive lane count.
    fn width(&self) -> usize;
    /// Security-matched `(blowup, initial_queries, pow_bits)` for auxiliary ZK mask
    /// WHIR openings (inherits active classical / PQ-128 profile parameters instead of
    /// hardcoding classical-only query counts).
    fn zk_mask_params(&self) -> (usize, usize, usize) {
        (4, 124, 0)
    }
    /// Declared per-source opening lifetime, if this backend bounds reuse.
    /// None means the backend does not expose a finite opening limit.
    fn opening_limit(&self) -> Option<usize> {
        None
    }
    /// Remaining private allowance, when tracked by the retained owner.
    /// This is a preflight observation, not an atomic multi-source reservation.
    fn remaining_openings(&self, _state: &Self::State) -> Result<Option<usize>, Self::Error> {
        Ok(None)
    }
    /// Complete context used together with the root for alias decisions.
    fn context(&self) -> Result<H::Output, Self::Error>;
    /// Normalize a checked claim for this backend's transcript representation.
    /// The legacy default retains its original wire bytes.
    fn normalize_claim(
        &self,
        query: Vec<MatrixPair<F>>,
        values: Vec<F>,
    ) -> Result<(Vec<MatrixPair<F>>, Vec<F>), Self::Error> {
        Ok((query, values))
    }
    /// Normalize public/proof scalar values for this backend's wire contract.
    fn normalize_values(&self, values: Vec<F>) -> Vec<F> {
        values
    }
    /// Reject unsupported encodings in already serialized proof responses.
    fn validate_values(&self, _values: &[F]) -> Result<(), Self::Error> {
        Ok(())
    }
    /// Authenticate one caller-derived ordered matrix response.
    fn open(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        query: &[MatrixPair<F>],
        value: &[F],
    ) -> Result<Self::SingleProof, Self::Error>;
    /// Verify one response against the independently expected source root.
    fn verify(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        query: &[MatrixPair<F>],
        value: &[F],
        proof: &Self::SingleProof,
    ) -> Result<(), Self::Error>;
    /// Commit an original logical table, with fresh private randomness if needed.
    fn commit<R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        rng: &mut R,
    ) -> Result<(Commitment<H::Output>, Self::State), Self::Error>;
    /// Commit a group of logical tables sharing `self` (default commits each independently;
    /// LiftWHIR commits the group into a single joint SHA-512 Merkle tree).
    fn commit_group<R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error> {
        let mut comms = Vec::with_capacity(tables.len());
        let mut states = Vec::with_capacity(tables.len());
        for table in tables {
            let (c, s) = self.commit(table, rng)?;
            comms.push(c);
            states.push(s);
        }
        Ok((comms, states))
    }
    /// Borrow the retained logical table for prover-side algebra.
    fn table(state: &Self::State) -> &PackedTable<F>;
    /// Release a batch of retained prover states (parallelized by backends holding large codewords).
    fn drop_states(states: Vec<Self::State>) {
        drop(states);
    }
    /// Authenticate all expected ordered claims against this exact source root.
    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Self::BatchProof, Self::Error>;
    /// Verify all caller-derived claims, using no private table or source state.
    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Self::BatchProof,
    ) -> Result<(), Self::Error>;
    /// Authenticate the same ordered query list across multiple commitments sharing `self`.
    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<Self::MultiRootProof, Self::Error>;
    /// Verify the same ordered query list across multiple commitments sharing `self`.
    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error>;
    /// Commit a group of tables using optional per-table public `LiftRowLayout` templates
    /// (allowing LiftWHIR backends to store only unique non-zero physical rows).
    /// Non-lifted backends default to `commit_group`.
    fn commit_group_with_layouts<R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        _layouts: &[LiftRowLayout],
        rng: &mut R,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error> {
        self.commit_group(tables, rng)
    }
    /// Commit an owned group of tables using public `LiftRowLayout` templates,
    /// canonicalizing in place to avoid cloning full witness tables during commit.
    fn commit_group_with_layouts_owned<R: Rng + CryptoRng>(
        &self,
        tables: Vec<PackedTable<F>>,
        layouts: &[LiftRowLayout],
        rng: &mut R,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error> {
        self.commit_group_with_layouts(&tables, layouts, rng)
    }
    /// Number of LiftWHIR logical rows (`2^{lift_vars}`), or `None` for non-lifted backends.
    fn lift_logical_rows(&self) -> Option<usize> {
        None
    }
    /// Number of scalar elements per LiftWHIR physical row (`2^{inner.num_vars}`), or `None`.
    fn lift_row_len(&self) -> Option<usize> {
        None
    }
    /// Whether sparse `BatchFold` (non-hiding or ZK-blinded) is active on this PCS role.
    fn has_batchfold(&self) -> bool {
        false
    }
    /// Commit pre-extracted compact LiftWHIR physical-row buffers directly into ONE joint tree,
    /// skipping inverse Möbius restoration and dropping `evals` before Merkle tree construction
    /// (`keep_evals = false`) so the caller never materializes dense `PackedTable`s!
    fn commit_lift_evals_suspended<R: Rng + CryptoRng>(
        &self,
        _evals_per_table: Vec<Vec<F>>,
        _rng: &mut R,
    ) -> Option<Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error>> {
        None
    }
    /// Restore compact physical-row `evals` into suspended LiftWHIR states right before opening.
    fn restore_lift_evals(&self, _states: &mut [Self::State], _evals_per_table: Vec<Vec<F>>) {}
    /// Zero-expansion Wave-11 compact LiftWHIR commit: borrows `u8` digit/borrow slices and
    /// split `sum_prod` slices directly (with `i32` integer Möbius + coset-windowed streaming,
    /// NEVER allocating 30–60 GiB of expanded `Vec<F>` tables!).
    fn commit_lift_compact_suspended<R: Rng + CryptoRng>(
        &self,
        _sources: &[LiftCompactRowRef<'_, F>],
        _rng: &mut R,
    ) -> Option<Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error>> {
        None
    }
    /// Restore compact `u8` / `Field` physical-row buffers into suspended LiftWHIR states
    /// (`O(1)` pointer move for `U8` tables — zero expansion!).
    fn restore_lift_evals_compact(
        &self,
        _states: &mut [Self::State],
        _sources: Vec<LiftCompactRestore<F>>,
    ) {
    }
    /// Clone this PCS parameter set with `extra_vars` additional logical Boolean variables
    /// (preserving blowup, query count, PoW bits, unit-columns, BatchFold, and ZK blinding)
    /// for Protocol-18 hypercube gate-stacking. Returns `None` if unsupported by this backend.
    fn clone_with_extra_logical_vars(&self, _extra_vars: usize) -> Option<Result<Self, Self::Error>>
    where
        Self: Sized,
    {
        None
    }
    /// Whether this PCS parameter set has zero-knowledge RS tail / half-space blinding enabled.
    fn is_zk_blinding(&self) -> bool {
        false
    }
    /// Suspend compact `LiftState.evals` during PIOP algebra (`hadamard`, `mult_gkr`, `monomial`)
    /// when `evals >= 2 GiB`, freeing `-7.5 GiB` at `K=64` / `-14.5 GiB` at `K=128` during GKR!
    fn suspend_lift_evals(&self, _states: &mut [Self::State]) {}
    /// Release dense `PackedTable`s inside prover states right before BatchFold opening
    /// (re-extracting suspended `LiftState.evals` table-by-table while dropping `table`),
    /// freeing ~19 GiB at K=64 / ~38 GiB at K=128.
    fn release_tables_for_batchfold_open(
        &self,
        _states: &mut [Self::State],
        _layouts: Option<&[LiftRowLayout]>,
    ) {
    }
    /// Authenticate multiple deferred query stages across a deduplicated list of commitments
    /// sharing `self` in ONE single opening proof (folding stage weights via Schwartz-Zippel `beta`).
    fn open_deferred_multi_root(
        &self,
        _t: &mut Transcript<F>,
        _roots: &[&Commitment<H::Output>],
        _states: &[&Self::State],
        _stages: &[DeferredStageClaim<F>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        panic!("open_deferred_multi_root is only implemented for WHIR/LiftWHIR backends")
    }
    /// Authenticate multiple deferred query stages with explicit per-table `LiftRowLayout` templates.
    fn open_deferred_multi_root_with_layouts(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        stages: &[DeferredStageClaim<F>],
        _layouts: &[LiftRowLayout],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        self.open_deferred_multi_root(t, roots, states, stages)
    }
    /// Check that the first `early` tables and the last `late` tables occupy
    /// one joint witness tree in that order. The intervening `keys` tables
    /// are committed by the setup. This check supplements authentication
    /// when later messages reveal the borrow commitments in direct v16.
    fn deferred_witness_group(
        &self,
        _proof: &Self::MultiRootProof,
        _early: usize,
        _keys: usize,
        _late: usize,
    ) -> bool {
        false
    }
    /// Verify multiple deferred query stages across a deduplicated list of commitments
    /// sharing `self` in ONE single opening proof.
    fn verify_deferred_multi_root(
        &self,
        _t: &mut Transcript<F>,
        _roots: &[&Commitment<H::Output>],
        _stages: &[DeferredStageClaim<F>],
        _proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        panic!("verify_deferred_multi_root is only implemented for WHIR/LiftWHIR backends")
    }
    /// Verify multiple deferred query stages with explicit per-table `LiftRowLayout` templates.
    fn verify_deferred_multi_root_with_layouts(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        stages: &[DeferredStageClaim<F>],
        _layouts: &[LiftRowLayout],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        self.verify_deferred_multi_root(t, roots, stages, proof)
    }
    /// OTP-blinded HVZK (`z_IP = 0`) variant of `open_deferred_multi_root_with_layouts`:
    /// blinds `row_evals`, `cross_evals`, and the opening mask claim using OTPs allocated from
    /// `alloc_otp`, absorbing `masked_stages` in the transcript and returning the proof plus
    /// exact linear OTP checks to verify against the upfront `aux_mask` commitment.
    #[allow(clippy::too_many_arguments)]
    fn open_deferred_multi_root_blinded(
        &self,
        _t: &mut Transcript<F>,
        _roots: &[&Commitment<H::Output>],
        _states: &[&Self::State],
        _real_stages: &[DeferredStageClaim<F>],
        _masked_stages: &[DeferredStageClaim<F>],
        _stage_value_otp_offsets: &[Vec<Vec<usize>>],
        _stage_value_otps: &[Vec<Vec<Vec<F>>>],
        _layouts: Option<&[LiftRowLayout]>,
        _alloc_otp: &mut dyn FnMut(usize) -> Result<(usize, Vec<F>), String>,
    ) -> Result<(Self::MultiRootProof, Vec<BlindedLinearCheck<F>>), Self::Error> {
        panic!("open_deferred_multi_root_blinded is only implemented for WHIR/LiftWHIR backends")
    }
    /// Verify an OTP-blinded HVZK (`z_IP = 0`) deferred multi-root opening against `masked_stages`,
    /// returning the exact linear OTP checks to verify against the upfront `aux_mask` commitment.
    #[allow(clippy::too_many_arguments)]
    fn verify_deferred_multi_root_blinded(
        &self,
        _t: &mut Transcript<F>,
        _roots: &[&Commitment<H::Output>],
        _masked_stages: &[DeferredStageClaim<F>],
        _stage_value_otp_offsets: &[Vec<Vec<usize>>],
        _layouts: Option<&[LiftRowLayout]>,
        _proof: &Self::MultiRootProof,
        _alloc_otp_offset: &mut dyn FnMut(usize) -> Result<usize, String>,
    ) -> Result<Vec<BlindedLinearCheck<F>>, Self::Error> {
        panic!("verify_deferred_multi_root_blinded is only implemented for WHIR/LiftWHIR backends")
    }
}
impl<F, H, C> CanonicalPcs<F, H> for Parameters<C>
where
    F: PrimeField + Serialize,
    H: Hash + Send + Sync,
    C: RowCode<F> + Serialize,
{
    type State = State<F, H>;
    type BatchProof = BatchOpening<F, H::Output>;
    type SingleProof = Opening<F, H::Output>;
    type MultiRootProof = Vec<BatchOpening<F, H::Output>>;
    const LINEAR_DOMAIN: &'static [u8] = b"packed canonical linear relations v1";
    const ACCUMULATOR_DOMAIN: &'static [u8] = b"packed accumulator canonical linkage v1";
    const NTT_DOMAIN: &'static [u8] = b"packed tensor NTT v2";
    const RELATION_DOMAIN: &'static [u8] = b"HasteBoots canonical packed relation v2";
    type Error = super::Error;
    const REGISTRY_DOMAIN: &'static [u8] = b"packed deferred opening registry v1";
    const CLAIM_DOMAIN: &'static [u8] = b"packed deferred opening claim v1";
    const SEAL_DOMAIN: &'static [u8] = b"packed deferred opening seal v1";
    fn num_vars(&self) -> usize {
        Parameters::num_vars(self)
    }
    fn width(&self) -> usize {
        Parameters::width(self)
    }
    fn context(&self) -> Result<H::Output, Self::Error> {
        self.context_digest::<F, H>()
    }
    fn open(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        query: &[MatrixPair<F>],
        value: &[F],
    ) -> Result<Self::SingleProof, Self::Error> {
        Parameters::open::<F, H>(self, t, root, state, query, value)
    }
    fn verify(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        query: &[MatrixPair<F>],
        value: &[F],
        proof: &Self::SingleProof,
    ) -> Result<(), Self::Error> {
        Parameters::verify::<F, H>(self, t, root, query, value, proof)
    }
    fn commit<R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        _rng: &mut R,
    ) -> Result<(Commitment<H::Output>, Self::State), Self::Error> {
        Parameters::commit::<F, H>(self, table)
    }
    fn table(state: &Self::State) -> &PackedTable<F> {
        state.table()
    }
    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Self::BatchProof, Self::Error> {
        Parameters::open_many::<F, H>(self, t, root, state, queries, values)
    }
    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Self::BatchProof,
    ) -> Result<(), Self::Error> {
        Parameters::verify_many::<F, H>(self, t, root, queries, values, proof)
    }
    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        roots
            .iter()
            .zip(states)
            .zip(values_per_root)
            .map(|((r, s), v)| Parameters::open_many::<F, H>(self, t, r, s, queries, v))
            .collect()
    }
    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        if proof.len() != roots.len() || values_per_root.len() != roots.len() {
            return Err(super::Error("multi-root proof count mismatch"));
        }
        for ((r, v), p) in roots.iter().zip(values_per_root).zip(proof) {
            Parameters::verify_many::<F, H>(self, t, r, queries, v, p)?;
        }
        Ok(())
    }
}
impl<F, EF, H> CanonicalPcs<F, H> for masked_polyfrim::Parameters<F, EF>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    type State = masked_polyfrim::State<F, EF, H>;
    type BatchProof = masked_polyfrim::Proof<EF, H::Output>;
    type SingleProof = masked_polyfrim::Proof<EF, H::Output>;
    type MultiRootProof = Vec<masked_polyfrim::Proof<EF, H::Output>>;
    const LINEAR_DOMAIN: &'static [u8] = b"masked packed canonical linear relations v2";
    const ACCUMULATOR_DOMAIN: &'static [u8] = b"masked packed accumulator canonical linkage v2";
    const NTT_DOMAIN: &'static [u8] = b"masked packed tensor NTT v2";
    const RELATION_DOMAIN: &'static [u8] = b"HasteBoots masked packed relation v2";
    type Error = masked_polyfrim::Error;
    const REGISTRY_DOMAIN: &'static [u8] = b"masked packed opening registry v2";
    const CLAIM_DOMAIN: &'static [u8] = b"masked packed opening claim v2";
    const SEAL_DOMAIN: &'static [u8] = b"masked packed opening seal v2";
    fn opening_limit(&self) -> Option<usize> {
        Some(self.max_openings())
    }
    fn remaining_openings(&self, state: &Self::State) -> Result<Option<usize>, Self::Error> {
        Ok(Some(self.max_openings().saturating_sub(state.spent()?)))
    }
    fn num_vars(&self) -> usize {
        self.num_vars()
    }
    fn width(&self) -> usize {
        self.width()
    }
    fn context(&self) -> Result<H::Output, Self::Error> {
        Ok(self.context_digest::<H>())
    }
    fn normalize_claim(
        &self,
        query: Vec<MatrixPair<F>>,
        values: Vec<F>,
    ) -> Result<(Vec<MatrixPair<F>>, Vec<F>), Self::Error> {
        let (mut queries, mut values) = self.claims(&[query], &[values])?;
        Ok((queries.remove(0), values.remove(0)))
    }
    fn normalize_values(&self, values: Vec<F>) -> Vec<F> {
        values.into_iter().map(|v| v.canonicalized()).collect()
    }
    fn validate_values(&self, values: &[F]) -> Result<(), Self::Error> {
        if values.iter().any(|v| !v.is_canonical()) {
            Err(masked_polyfrim::Error(
                "noncanonical public packed response",
            ))
        } else {
            Ok(())
        }
    }
    fn open(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        query: &[MatrixPair<F>],
        value: &[F],
    ) -> Result<Self::SingleProof, Self::Error> {
        self.open_many::<H>(t, root, state, &[query.to_vec()], &[value.to_vec()])
    }
    fn verify(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        query: &[MatrixPair<F>],
        value: &[F],
        proof: &Self::SingleProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, &[query.to_vec()], &[value.to_vec()], proof)
    }
    fn commit<R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        rng: &mut R,
    ) -> Result<(Commitment<H::Output>, Self::State), Self::Error> {
        self.commit::<H, R>(table, rng)
    }
    fn table(state: &Self::State) -> &PackedTable<F> {
        state.table()
    }
    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Self::BatchProof, Self::Error> {
        self.open_many::<H>(t, root, state, queries, values)
    }
    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Self::BatchProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, queries, values, proof)
    }
    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        roots
            .iter()
            .zip(states)
            .zip(values_per_root)
            .map(|((r, s), v)| self.open_many::<H>(t, r, s, queries, v))
            .collect()
    }
    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        if proof.len() != roots.len() || values_per_root.len() != roots.len() {
            return Err(masked_polyfrim::Error("multi-root proof count mismatch"));
        }
        for ((r, v), p) in roots.iter().zip(values_per_root).zip(proof) {
            self.verify_many::<H>(t, r, queries, v, p)?;
        }
        Ok(())
    }
}

impl<F, EF, H> CanonicalPcs<F, H> for masked_polyfrim::joint::Parameters<F, EF>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    type State = masked_polyfrim::State<F, EF, H>;
    type BatchProof = masked_polyfrim::joint::Proof<EF, H::Output>;
    type SingleProof = masked_polyfrim::joint::Proof<EF, H::Output>;
    type MultiRootProof = Vec<masked_polyfrim::joint::Proof<EF, H::Output>>;
    const LINEAR_DOMAIN: &'static [u8] =
        b"joint-source masked packed canonical linear relations v1";
    const ACCUMULATOR_DOMAIN: &'static [u8] =
        b"joint-source masked packed accumulator canonical linkage v1";
    const NTT_DOMAIN: &'static [u8] = b"joint-source masked packed tensor NTT v1";
    const RELATION_DOMAIN: &'static [u8] = b"HasteBoots joint-source masked packed relation v1";
    type Error = masked_polyfrim::Error;
    const REGISTRY_DOMAIN: &'static [u8] = b"joint-source masked packed opening registry v1";
    const CLAIM_DOMAIN: &'static [u8] = b"joint-source masked packed opening claim v1";
    const SEAL_DOMAIN: &'static [u8] = b"joint-source masked packed opening seal v1";
    fn opening_limit(&self) -> Option<usize> {
        Some(self.max_openings())
    }
    fn remaining_openings(&self, state: &Self::State) -> Result<Option<usize>, Self::Error> {
        Ok(Some(self.max_openings().saturating_sub(state.spent()?)))
    }
    fn num_vars(&self) -> usize {
        self.num_vars()
    }
    fn width(&self) -> usize {
        self.width()
    }
    fn context(&self) -> Result<H::Output, Self::Error> {
        Ok(self.context_digest::<H>())
    }
    fn normalize_claim(
        &self,
        query: Vec<MatrixPair<F>>,
        values: Vec<F>,
    ) -> Result<(Vec<MatrixPair<F>>, Vec<F>), Self::Error> {
        let (mut queries, mut values) = self.claims(&[query], &[values])?;
        Ok((queries.remove(0), values.remove(0)))
    }
    fn normalize_values(&self, values: Vec<F>) -> Vec<F> {
        values.into_iter().map(|v| v.canonicalized()).collect()
    }
    fn validate_values(&self, values: &[F]) -> Result<(), Self::Error> {
        if values.iter().any(|v| !v.is_canonical()) {
            Err(masked_polyfrim::Error(
                "noncanonical public packed response",
            ))
        } else {
            Ok(())
        }
    }
    fn open(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        query: &[MatrixPair<F>],
        value: &[F],
    ) -> Result<Self::SingleProof, Self::Error> {
        self.open_many::<H>(t, root, state, &[query.to_vec()], &[value.to_vec()])
    }
    fn verify(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        query: &[MatrixPair<F>],
        value: &[F],
        proof: &Self::SingleProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, &[query.to_vec()], &[value.to_vec()], proof)
    }
    fn commit<R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        rng: &mut R,
    ) -> Result<(Commitment<H::Output>, Self::State), Self::Error> {
        self.commit::<H, R>(table, rng)
    }
    fn table(state: &Self::State) -> &PackedTable<F> {
        state.table()
    }
    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Self::BatchProof, Self::Error> {
        self.open_many::<H>(t, root, state, queries, values)
    }
    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Self::BatchProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, queries, values, proof)
    }
    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        roots
            .iter()
            .zip(states)
            .zip(values_per_root)
            .map(|((r, s), v)| self.open_many::<H>(t, r, s, queries, v))
            .collect()
    }
    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        if proof.len() != roots.len() || values_per_root.len() != roots.len() {
            return Err(masked_polyfrim::Error("multi-root proof count mismatch"));
        }
        for ((r, v), p) in roots.iter().zip(values_per_root).zip(proof) {
            self.verify_many::<H>(t, r, queries, v, p)?;
        }
        Ok(())
    }
}

impl<F, EF, H> CanonicalPcs<F, H> for masked_polyfrim::aggregated::Parameters<F, EF>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    type State = masked_polyfrim::State<F, EF, H>;
    type BatchProof = masked_polyfrim::aggregated::Proof<EF, H::Output>;
    type SingleProof = masked_polyfrim::aggregated::Proof<EF, H::Output>;
    type MultiRootProof = Vec<masked_polyfrim::aggregated::Proof<EF, H::Output>>;
    const LINEAR_DOMAIN: &'static [u8] =
        b"aggregated-query masked packed canonical linear relations v1";
    const ACCUMULATOR_DOMAIN: &'static [u8] =
        b"aggregated-query masked packed accumulator canonical linkage v1";
    const NTT_DOMAIN: &'static [u8] = b"aggregated-query masked packed tensor NTT v1";
    const RELATION_DOMAIN: &'static [u8] = b"HasteBoots aggregated-query masked packed relation v1";
    type Error = masked_polyfrim::Error;
    const REGISTRY_DOMAIN: &'static [u8] = b"aggregated-query masked packed opening registry v1";
    const CLAIM_DOMAIN: &'static [u8] = b"aggregated-query masked packed opening claim v1";
    const SEAL_DOMAIN: &'static [u8] = b"aggregated-query masked packed opening seal v1";
    fn opening_limit(&self) -> Option<usize> {
        Some(self.max_openings())
    }
    fn remaining_openings(&self, state: &Self::State) -> Result<Option<usize>, Self::Error> {
        Ok(Some(self.max_openings().saturating_sub(state.spent()?)))
    }
    fn num_vars(&self) -> usize {
        self.num_vars()
    }
    fn width(&self) -> usize {
        self.width()
    }
    fn context(&self) -> Result<H::Output, Self::Error> {
        Ok(self.context_digest::<H>())
    }
    fn normalize_claim(
        &self,
        query: Vec<MatrixPair<F>>,
        values: Vec<F>,
    ) -> Result<(Vec<MatrixPair<F>>, Vec<F>), Self::Error> {
        let (mut queries, mut values) = self.claims(&[query], &[values])?;
        Ok((queries.remove(0), values.remove(0)))
    }
    fn normalize_values(&self, values: Vec<F>) -> Vec<F> {
        values.into_iter().map(|v| v.canonicalized()).collect()
    }
    fn validate_values(&self, values: &[F]) -> Result<(), Self::Error> {
        if values.iter().any(|v| !v.is_canonical()) {
            Err(masked_polyfrim::Error(
                "noncanonical public packed response",
            ))
        } else {
            Ok(())
        }
    }
    fn open(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        query: &[MatrixPair<F>],
        value: &[F],
    ) -> Result<Self::SingleProof, Self::Error> {
        self.open_many::<H>(t, root, state, &[query.to_vec()], &[value.to_vec()])
    }
    fn verify(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        query: &[MatrixPair<F>],
        value: &[F],
        proof: &Self::SingleProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, &[query.to_vec()], &[value.to_vec()], proof)
    }
    fn commit<R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        rng: &mut R,
    ) -> Result<(Commitment<H::Output>, Self::State), Self::Error> {
        self.commit::<H, R>(table, rng)
    }
    fn table(state: &Self::State) -> &PackedTable<F> {
        state.table()
    }
    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Self::BatchProof, Self::Error> {
        self.open_many::<H>(t, root, state, queries, values)
    }
    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Self::BatchProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, queries, values, proof)
    }
    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        roots
            .iter()
            .zip(states)
            .zip(values_per_root)
            .map(|((r, s), v)| self.open_many::<H>(t, r, s, queries, v))
            .collect()
    }
    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        if proof.len() != roots.len() || values_per_root.len() != roots.len() {
            return Err(masked_polyfrim::Error("multi-root proof count mismatch"));
        }
        for ((r, v), p) in roots.iter().zip(values_per_root).zip(proof) {
            self.verify_many::<H>(t, r, queries, v, p)?;
        }
        Ok(())
    }
}

impl<F, EF, H> CanonicalPcs<F, H> for super::polyfrim::Parameters<F, EF>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    type State = super::polyfrim::State<F, EF, H>;
    type BatchProof = super::polyfrim::Proof<EF, H::Output>;
    type SingleProof = super::polyfrim::Proof<EF, H::Output>;
    type MultiRootProof = Vec<super::polyfrim::Proof<EF, H::Output>>;
    const LINEAR_DOMAIN: &'static [u8] = b"unmasked packed canonical linear relations v1";
    const ACCUMULATOR_DOMAIN: &'static [u8] = b"unmasked packed accumulator canonical linkage v1";
    const NTT_DOMAIN: &'static [u8] = b"unmasked packed tensor NTT v1";
    const RELATION_DOMAIN: &'static [u8] = b"HasteBoots unmasked packed relation v1";
    type Error = super::polyfrim::Error;
    const REGISTRY_DOMAIN: &'static [u8] = b"unmasked packed opening registry v1";
    const CLAIM_DOMAIN: &'static [u8] = b"unmasked packed opening claim v1";
    const SEAL_DOMAIN: &'static [u8] = b"unmasked packed opening seal v1";
    fn num_vars(&self) -> usize {
        self.num_vars()
    }
    fn width(&self) -> usize {
        self.width()
    }
    fn context(&self) -> Result<H::Output, Self::Error> {
        Ok(self.context_digest::<H>())
    }
    fn normalize_claim(
        &self,
        query: Vec<MatrixPair<F>>,
        values: Vec<F>,
    ) -> Result<(Vec<MatrixPair<F>>, Vec<F>), Self::Error> {
        let (mut queries, mut values) = self.claims(&[query], &[values])?;
        Ok((queries.remove(0), values.remove(0)))
    }
    fn normalize_values(&self, values: Vec<F>) -> Vec<F> {
        values.into_iter().map(|v| v.canonicalized()).collect()
    }
    fn validate_values(&self, values: &[F]) -> Result<(), Self::Error> {
        if values.iter().any(|v| !v.is_canonical()) {
            Err(super::polyfrim::Error(
                "noncanonical public packed response",
            ))
        } else {
            Ok(())
        }
    }
    fn open(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        query: &[MatrixPair<F>],
        value: &[F],
    ) -> Result<Self::SingleProof, Self::Error> {
        self.open_many::<H>(t, root, state, &[query.to_vec()], &[value.to_vec()])
    }
    fn verify(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        query: &[MatrixPair<F>],
        value: &[F],
        proof: &Self::SingleProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, &[query.to_vec()], &[value.to_vec()], proof)
    }
    fn commit<R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        _rng: &mut R,
    ) -> Result<(Commitment<H::Output>, Self::State), Self::Error> {
        self.commit::<H>(table)
    }
    fn table(state: &Self::State) -> &PackedTable<F> {
        state.table()
    }
    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Self::BatchProof, Self::Error> {
        self.open_many::<H>(t, root, state, queries, values)
    }
    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Self::BatchProof,
    ) -> Result<(), Self::Error> {
        self.verify_many::<H>(t, root, queries, values, proof)
    }
    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        roots
            .iter()
            .zip(states)
            .zip(values_per_root)
            .map(|((r, s), v)| self.open_many::<H>(t, r, s, queries, v))
            .collect()
    }
    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        if proof.len() != roots.len() || values_per_root.len() != roots.len() {
            return Err(super::polyfrim::Error("multi-root proof count mismatch"));
        }
        for ((r, v), p) in roots.iter().zip(values_per_root).zip(proof) {
            self.verify_many::<H>(t, r, queries, v, p)?;
        }
        Ok(())
    }
}
