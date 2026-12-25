//! Complete final key-switch stage with zero-helper-commitment LogUp-GKR comparisons.
pub use super::Parameters;
use super::*;

pub type Proof<F, EF, O, S, B, M> =
    BackendProof<F, O, S, B, packed_decomposition::canonical::gkr::Proof<F, EF, O, M>>;

/// Prove original-key products, canonical negative-a digits via LogUp-GKR, and extraction.
pub fn prove<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<Proof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_inner::<F, EF, H, P, R, comparison::Gkr>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify using only trusted key/parameters and the original public endpoints.
pub fn verify<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &Proof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_inner::<F, EF, H, P, comparison::Gkr>(trans, pp, key, acc, a, b, proof)
}

/// Final key-switch proof with TRUE inline HyperPlonk-masked LogUp-GKR comparisons.
pub type ZkProof<F, EF, O, S, B, M> =
    BackendProof<F, O, S, B, packed_decomposition::canonical::gkr::ZkProof<F, EF, O, M>>;

/// Prove key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn prove_zk<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<ZkProof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_inner::<F, EF, H, P, R, comparison::GkrZk>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn verify_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &ZkProof<F, EF, H::Output, P::SingleProof, P::BatchProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_inner::<F, EF, H, P, comparison::GkrZk>(trans, pp, key, acc, a, b, proof)
}

/// Batched final key-switch proof with multi-root NTT, product, and LogUp-GKR comparisons.
pub type BatchedProof<F, EF, O, S, M> =
    BatchedBackendProof<F, O, S, M, packed_decomposition::canonical::gkr::Proof<F, EF, O, M>>;

/// Prove batched final key-switch stage (collapsing ~96 small WHIR proofs into 7).
pub fn prove_batched<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<BatchedProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_batched_inner::<F, EF, H, P, R, comparison::Gkr>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify batched final key-switch stage.
pub fn verify_batched<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &BatchedProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_batched_inner::<F, EF, H, P, comparison::Gkr>(trans, pp, key, acc, a, b, proof)
}

/// Batched final key-switch proof with TRUE inline HyperPlonk-masked LogUp-GKR comparisons.
pub type BatchedZkProof<F, EF, O, S, M> =
    BatchedBackendProof<F, O, S, M, packed_decomposition::canonical::gkr::ZkProof<F, EF, O, M>>;

/// Prove batched final key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn prove_batched_zk<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<BatchedZkProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_batched_inner::<F, EF, H, P, R, comparison::GkrZk>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify batched final key-switch stage with TRUE inline HyperPlonk-masked LogUp-GKR.
pub fn verify_batched_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &BatchedZkProof<F, EF, H::Output, P::SingleProof, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_batched_inner::<F, EF, H, P, comparison::GkrZk>(trans, pp, key, acc, a, b, proof)
}

/// Deferred-Role-2 key-switch proof (`Protocol-13`): collapses all 6 Role-2 openings
/// into ONE single `role2_opening` + Plaintext-RHS Multiplicative-GKR decomposition.
pub type DeferredProof<F, EF, O, M> = DeferredBackendProof<
    O,
    packed_relation::BatchedCanonicalRelationProof<F, ()>,
    packed_decomposition::canonical::gkr::MultProof<F, EF, O, ()>,
    M,
    Extraction<F, ()>,
>;

/// Prove deferred-Role-2 key-switch stage (`Protocol-13`).
pub fn prove_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<DeferredProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_deferred_gkr_inner::<F, EF, H, P, R>(trans, pp, key, acc, a, b, coefficients, rng)
}

/// Verify deferred-Role-2 key-switch stage (`Protocol-13`).
pub fn verify_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &DeferredProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_deferred_gkr_inner::<F, EF, H, P>(trans, pp, key, acc, a, b, proof)
}

/// Virtual-Input deferred-Role-2 key-switch proof (`Protocol-16`): ZERO Role-2 `input` commitment
/// and ZERO `packed_linear` subproof (`26` witness tables instead of `27`).
pub type VirtualDeferredProof<F, EF, O, M> = super::VirtualDeferredBackendProof<
    F,
    O,
    packed_relation::BatchedCanonicalRelationProof<F, ()>,
    packed_decomposition::canonical::gkr::VirtualMultProof<F, EF, O, ()>,
    M,
    Extraction<F, ()>,
>;

/// Prove Virtual-Input deferred-Role-2 key-switch stage (`Protocol-16`).
pub fn prove_virtual_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<VirtualDeferredProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_virtual_deferred_gkr_inner::<F, EF, H, P, R>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify Virtual-Input deferred-Role-2 key-switch stage (`Protocol-16`).
pub fn verify_virtual_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &VirtualDeferredProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_virtual_deferred_gkr_inner::<F, EF, H, P>(trans, pp, key, acc, a, b, proof)
}

/// Fused `K`-gate Virtual-Input Role-2 key-switch proof (`Protocol-16` Multi-PBS).
pub type BatchedVirtualFusedProof<F, EF, O, M> =
    super::BatchedVirtualFusedBackendProof<F, EF, O, M>;

/// Constant-size-in-`K` Hypercube-Stacked Zero-Acc Role-2 key-switch proof (`Protocol-18` Wave 7).
pub type HypercubeKeySwitchProof<F, EF, O, M> = super::HypercubeKeySwitchProof<F, EF, O, M>;

/// Committed state for Phase 1 of Hypercube-Stacked Zero-Acc Role-2 key-switching.
pub type HypercubeKsCommitted<F, H, P> = super::HypercubeKsCommitted<F, H, P>;

pub fn commit_hypercube_ks_stacked<F, H, P, R>(
    pp: &Parameters<'_, P>,
    cfg: &Config,
    coefficients_per_gate: &[Vec<PackedTable<F>>],
    rng: &mut R,
) -> Result<HypercubeKsCommitted<F, H, P>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::commit_hypercube_ks_stacked_inner::<F, H, P, R>(pp, cfg, coefficients_per_gate, rng)
}

#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_ks_zero_acc_committed<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    committed: HypercubeKsCommitted<F, H, P>,
    out_as: &[&[F]],
    out_bs: &[F],
    final_acc_b0s: &[F],
    q_fin_poly: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_gate: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_half: &algebra::matrix_weighted::MatrixPair<F>,
    a_final_at_q: &[F],
    defer_ks_key_opening: bool,
    rng: &mut R,
) -> Result<
    (
        HypercubeKeySwitchProof<F, EF, H::Output, P::MultiRootProof>,
        Option<Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    let (proof, deferred, _, _) =
        super::prove_hypercube_ks_zero_acc_committed_inner::<F, EF, H, P, R>(
            trans,
            pp,
            key,
            committed,
            out_as,
            out_bs,
            final_acc_b0s,
            q_fin_poly,
            q_fin_gate,
            q_fin_half,
            a_final_at_q,
            defer_ks_key_opening,
            false,
            rng,
        )?;
    Ok((proof, deferred))
}

#[allow(clippy::too_many_arguments)]
pub fn prove_hypercube_ks_zero_acc_committed_zero_wire<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    committed: HypercubeKsCommitted<F, H, P>,
    out_as: &[&[F]],
    out_bs: &[F],
    final_acc_b0s: &[F],
    q_fin_poly: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_gate: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_half: &algebra::matrix_weighted::MatrixPair<F>,
    a_final_at_q: &[F],
    defer_ks_key_opening: bool,
    rng: &mut R,
) -> Result<
    (
        HypercubeKeySwitchProof<F, EF, H::Output, P::MultiRootProof>,
        Option<Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
        Vec<F>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_hypercube_ks_zero_acc_committed_inner::<F, EF, H, P, R>(
        trans,
        pp,
        key,
        committed,
        out_as,
        out_bs,
        final_acc_b0s,
        q_fin_poly,
        q_fin_gate,
        q_fin_half,
        a_final_at_q,
        defer_ks_key_opening,
        true,
        rng,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn verify_hypercube_ks_zero_acc<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    out_as: &[&[F]],
    out_bs: &[F],
    final_acc_b0s: &[F],
    q_fin_poly: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_gate: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_half: &algebra::matrix_weighted::MatrixPair<F>,
    a_final_at_q: &[F],
    proof: &HypercubeKeySwitchProof<F, EF, H::Output, P::MultiRootProof>,
    defer_ks_key_opening: bool,
) -> Result<Option<Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let (deferred, _) = super::verify_hypercube_ks_zero_acc_inner::<F, EF, H, P>(
        trans,
        pp,
        key,
        Some(out_as),
        Some(out_bs),
        None,
        final_acc_b0s,
        q_fin_poly,
        q_fin_gate,
        q_fin_half,
        a_final_at_q,
        proof,
        defer_ks_key_opening,
    )?;
    Ok(deferred)
}

#[allow(clippy::too_many_arguments)]
pub fn verify_hypercube_ks_zero_acc_zero_wire<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    target_eval_override: &[F],
    final_acc_b0s: &[F],
    q_fin_poly: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_gate: &[algebra::matrix_weighted::MatrixPair<F>],
    q_fin_half: &algebra::matrix_weighted::MatrixPair<F>,
    a_final_at_q: &[F],
    proof: &HypercubeKeySwitchProof<F, EF, H::Output, P::MultiRootProof>,
    defer_ks_key_opening: bool,
) -> Result<
    (
        Option<Vec<Vec<algebra::matrix_weighted::MatrixPair<F>>>>,
        Vec<algebra::matrix_weighted::MatrixPair<F>>,
    ),
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_hypercube_ks_zero_acc_inner::<F, EF, H, P>(
        trans,
        pp,
        key,
        None,
        None,
        Some(target_eval_override),
        final_acc_b0s,
        q_fin_poly,
        q_fin_gate,
        q_fin_half,
        a_final_at_q,
        proof,
        defer_ks_key_opening,
    )
}

/// Prove `K` key-switch instances with Virtual-Input, 3-Challenge Folded Shared-Key Product,
/// Cross-Gate Fused Multiplicative-GKR, and ONE `role2_opening` (`Protocol-16`).
#[allow(clippy::too_many_arguments)]
pub fn prove_batch_virtual_fused<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    coefficients_per_gate: &[Vec<PackedTable<F>>],
    rng: &mut R,
) -> Result<BatchedVirtualFusedProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_batch_virtual_fused_gkr_inner::<F, EF, H, P, R>(
        trans,
        pp,
        key,
        accs,
        as_slice,
        bs_slice,
        coefficients_per_gate,
        rng,
    )
}

/// Verify `K` fused Virtual-Input Role-2 key-switch instances (`Protocol-16`).
pub fn verify_batch_virtual_fused<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    proof: &BatchedVirtualFusedProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_batch_virtual_fused_gkr_inner::<F, EF, H, P>(
        trans, pp, key, accs, as_slice, bs_slice, proof,
    )
}

/// Shared-key `K`-gate batched Role-2 key-switch proof (`Protocol-15`).
pub type BatchedDeferredProof<F, EF, O, M> = super::BatchedDeferredBackendProof<
    O,
    packed_relation::BatchedCanonicalRelationProof<F, ()>,
    packed_decomposition::canonical::gkr::MultProof<F, EF, O, ()>,
    M,
    Extraction<F, ()>,
>;

/// Prove `K` key-switch instances sharing ONE joint Role-2 witness tree and ONE `role2_opening`.
#[allow(clippy::too_many_arguments)]
pub fn prove_batch_deferred<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    coefficients_per_gate: &[Vec<PackedTable<F>>],
    rng: &mut R,
) -> Result<BatchedDeferredProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_batch_deferred_gkr_inner::<F, EF, H, P, R>(
        trans,
        pp,
        key,
        accs,
        as_slice,
        bs_slice,
        coefficients_per_gate,
        rng,
    )
}

/// Verify `K` key-switch instances sharing ONE `role2_opening`.
pub fn verify_batch_deferred<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    accs: &[&[F]],
    as_slice: &[&[F]],
    bs_slice: &[F],
    proof: &BatchedDeferredProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_batch_deferred_gkr_inner::<F, EF, H, P>(
        trans, pp, key, accs, as_slice, bs_slice, proof,
    )
}

/// Deferred-Role-2 ZK key-switch proof (`Protocol-14`): Virtual-NTT (ZERO `ks.ev` / `ks.ntt`),
/// single `role2_opening` (19 tables), ZK-masked `product` + ZK-masked `extraction` +
/// Committed-RHS ZK LogUp-GKR (ZERO plaintext multiplicities!).
pub type DeferredZkProof<F, EF, O, M> = DeferredBackendProof<
    O,
    packed_relation::ZkDeferredRelationProof<F, EF, O>,
    packed_decomposition::canonical::gkr::CommittedZkProof<F, EF, O, ()>,
    M,
    ZkExtraction<F, EF, O>,
>;

/// Prove deferred-Role-2 ZK key-switch stage (`Protocol-14`).
pub fn prove_deferred_zk<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<DeferredZkProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_deferred_gkr_zk_inner::<F, EF, H, P, R>(
        trans,
        pp,
        key,
        acc,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify deferred-Role-2 ZK key-switch stage (`Protocol-14`).
pub fn verify_deferred_zk<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    acc: &[F],
    a: &[F],
    b: F,
    proof: &DeferredZkProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_deferred_gkr_zk_inner::<F, EF, H, P>(trans, pp, key, acc, a, b, proof)
}

/// Deferred-Role-2 ZK key-switch proof with hidden committed `final_accumulator` (`Protocol-14` Step 5):
/// ZERO plaintext `final_accumulator` elements on the wire!
pub type DeferredHiddenZkProof<F, EF, O, M> = DeferredBackendProof<
    O,
    packed_relation::ZkDeferredRelationProof<F, EF, O>,
    packed_decomposition::canonical::gkr::CommittedZkProof<F, EF, O, ()>,
    M,
    HiddenZkExtraction<F, EF, O>,
>;

/// Prove deferred-Role-2 ZK key-switch with hidden committed `final_accumulator` (`Protocol-14`).
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_zk_hidden<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    final_acc_root: &Commitment<H::Output>,
    final_acc_state: &P::State,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals: &[Vec<F>; 2],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    rng: &mut R,
) -> Result<DeferredHiddenZkProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_deferred_gkr_zk_hidden_inner::<F, EF, H, P, R>(
        trans,
        pp,
        key,
        acc,
        final_acc_root,
        final_acc_state,
        acc_base_coeff_query,
        acc_final_evals,
        a,
        b,
        coefficients,
        rng,
    )
}

/// Verify deferred-Role-2 ZK key-switch with hidden committed `final_accumulator` (`Protocol-14`).
#[allow(clippy::too_many_arguments)]
pub fn verify_deferred_zk_hidden<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    final_acc_root: &Commitment<H::Output>,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals: &[Vec<F>; 2],
    a: &[F],
    b: F,
    proof: &DeferredHiddenZkProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_deferred_gkr_zk_hidden_inner::<F, EF, H, P>(
        trans,
        pp,
        key,
        final_acc_root,
        acc_base_coeff_query,
        acc_final_evals,
        a,
        b,
        proof,
    )
}

/// Deferred-Role-2 full-transcript HVZK (`z_IP = 0`) key-switch proof with hidden committed
/// `final_accumulator` (`Protocol-14` Step 6): ZERO plaintext evaluations on the wire!
pub type DeferredHiddenHvzkProof<F, EF, O, M> = DeferredBackendProof<
    O,
    packed_relation::HvzkDeferredRelationProof<F>,
    packed_decomposition::canonical::gkr::HvzkCommittedProof<F, EF, O>,
    M,
    HiddenHvzkExtraction<F>,
>;

/// Prove deferred-Role-2 full-transcript HVZK key-switch with hidden committed `final_accumulator`.
#[allow(clippy::too_many_arguments)]
pub fn prove_deferred_hvzk_hidden<F, EF, H, P, R>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ProverKey<F, H, P>,
    acc: &[F],
    final_acc_root: &Commitment<H::Output>,
    final_acc_state: &P::State,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals_real: &[Vec<F>; 2],
    acc_final_evals_masked: &[Vec<F>; 2],
    acc_final_evals_otp_offsets: [usize; 2],
    a: &[F],
    b: F,
    coefficients: &[PackedTable<F>],
    aux: &mut crate::zk_aux::AuxZkProver<F, EF, H>,
    rng: &mut R,
) -> Result<DeferredHiddenHvzkProof<F, EF, H::Output, P::MultiRootProof>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    R: Rng + CryptoRng,
{
    super::prove_deferred_gkr_hvzk_hidden_inner::<F, EF, H, P, R>(
        trans,
        pp,
        key,
        acc,
        final_acc_root,
        final_acc_state,
        acc_base_coeff_query,
        acc_final_evals_real,
        acc_final_evals_masked,
        acc_final_evals_otp_offsets,
        a,
        b,
        coefficients,
        aux,
        rng,
    )
}

/// Verify deferred-Role-2 full-transcript HVZK key-switch with hidden committed `final_accumulator`.
#[allow(clippy::too_many_arguments)]
pub fn verify_deferred_hvzk_hidden<F, EF, H, P>(
    trans: &mut Transcript<F>,
    pp: &Parameters<'_, P>,
    key: &ExpectedKey<H::Output>,
    final_acc_root: &Commitment<H::Output>,
    acc_base_coeff_query: &[algebra::matrix_weighted::MatrixPair<F>],
    acc_final_evals_masked: &[Vec<F>; 2],
    acc_final_evals_otp_offsets: [usize; 2],
    a: &[F],
    b: F,
    aux: &mut crate::zk_aux::AuxZkVerifier<F, EF, H>,
    proof: &DeferredHiddenHvzkProof<F, EF, H::Output, P::MultiRootProof>,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    super::verify_deferred_gkr_hvzk_hidden_inner::<F, EF, H, P>(
        trans,
        pp,
        key,
        final_acc_root,
        acc_base_coeff_query,
        acc_final_evals_masked,
        acc_final_evals_otp_offsets,
        a,
        b,
        aux,
        proof,
    )
}
