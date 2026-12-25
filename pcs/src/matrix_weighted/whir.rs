//! Ordered matrix-weighted canonical PCS adapter backed by WHIR
//! (`refs/2024-1586.pdf`, Construction 5.1 + Construction 5.5 batching).

mod batchfold;
pub use batchfold::{BatchFoldProof, PlainBatchFoldProof, ZkBatchFoldProof};

use crate::{
    matrix_weighted::{
        Commitment,
        backend::{BlindedLinearCheck, CanonicalPcs, DeferredStageClaim},
    },
    utils::hash::Hash,
    whir,
};
use algebra::{
    AbstractExtensionField, Field, NTTField,
    matrix_weighted::{Matrix, MatrixPair, PackedTable, canonical_entries},
    transformation::AbstractNTT,
};
use helper::{FiatShamirTranscript, Transcript};
use rand::{CryptoRng, Rng};
use serde::{Deserialize, Serialize};

/// Invalid parameters, witness, or rejected WHIR opening.
pub use whir::Error;
use whir::{
    lift_equal_rows, lift_extract, lift_maps_issue, lift_read, lift_zero_row, LiftExtractError,
    LiftMapIssue, LiftRowLayout,
};

/// Default log2 lift factor (`2^3 = 8` interleaved rows -> `186` Role-0 physical rows)
/// used for large tables (`logical_vars >= 12`), cutting Role-0 proof size by ~40% while
/// preserving exact 75% zero-padding deduplication (`6/8` full, `3/8` half_dup).
pub const DEFAULT_LIFT_VARS: usize = 3;
/// Minimum `logical_vars` at which LiftWHIR interleaved coding is activated.
pub const LIFT_MIN_LOGICAL_VARS: usize = 12;

/// Matrix-weighted LiftWHIR opening proof (`refs/2026-1561.pdf`, Section 3.1).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftMatrixProof<F, E, O> {
    /// Per-query row-folded base-field evaluations `v_t[0..m*W]` before top-variable folding.
    pub row_evals: Vec<Vec<F>>,
    /// Underlying LiftWHIR proof on the `m`-times smaller folded row polynomial.
    pub lift_proof: whir::LiftProof<F, E, O>,
}

/// Multi-root batched LiftWHIR matrix-weighted opening proof sharing one query list across `R` tables.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LiftMultiMatrixProof<F, E, O> {
    /// Per-table, per-query row-folded base-field evaluations `row_evals[t][q][0..m*W]`.
    pub row_evals: Vec<Vec<Vec<F>>>,
    /// Single batched LiftWHIR proof across all `R * m` base-field rows.
    pub lift_proof: whir::LiftMultiRootProof<F, E, O>,
}

/// Deferred multi-stage LiftWHIR opening folding `S` stages across `U` unique tables
/// via one random challenge `beta` into ONE single `LiftMultiRootProof` (guaranteeing every
/// Role-0 table is opened at most once, cutting proof size / PoW / verify time AND keeping
/// VEIL opened queries strictly below `q = 4096`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeferredLiftMultiMatrixProof<F, E, O> {
    /// Per-stage, per-queried-table, per-query row-level base-field evaluations
    /// (`row_evals[s][pos][q_idx]` has length `num_rows * width`).
    pub row_evals: Vec<Vec<Vec<Vec<F>>>>,
    /// Cross-stage row evaluations `c_{u, s, r} = <T_{u, r}, W_s>` for `(u, s)` pairs where
    /// table `u` was NOT queried in stage `s` (in deterministic `(u, s)` order).
    pub cross_evals: Vec<Vec<E>>,
    /// Single LiftWHIR multi-root proof across all `U` unique tables.
    pub lift_proof: whir::LiftMultiRootProof<F, E, O>,
}

/// Deferred multi-stage plain WHIR opening folding `S` stages across `U` unique tables
/// via one random challenge `beta` into ONE single `SharedMultiRootProof`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeferredPlainMultiMatrixProof<F, E, O> {
    /// Cross-stage scalar evaluations `c_{u, s} = <T_u, W_s>` for `(u, s)` pairs where
    /// table `u` was NOT queried in stage `s` (in deterministic `(u, s)` order).
    pub cross_evals: Vec<E>,
    /// Single shared multi-root plain WHIR proof across all `U` unique tables.
    pub shared_proof: whir::SharedMultiRootProof<F, E, O>,
}

/// OTP-blinded HVZK (`z_IP = 0`) deferred multi-stage LiftWHIR opening proof:
/// every `row_evals` and `cross_evals` entry plus the VEIL opening mask claim is blinded
/// with a fresh OTP in `aux_mask`, linked via `y_eval_otp`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeferredLiftBlindedMultiMatrixProof<F, E, O> {
    /// OTP-blinded per-stage, per-queried-table, per-query row evaluations (`row_eval + r_row`).
    pub masked_row_evals: Vec<Vec<Vec<Vec<F>>>>,
    /// OTP-blinded cross-stage row evaluations (`cross_eval + r_cross`).
    pub masked_cross_evals: Vec<Vec<E>>,
    /// Combined OTP `r_M_role0 + sum_i row_challenges[i] * row_claim_otp[i]` (100% uniform).
    pub y_eval_otp: E,
    /// Single blinded LiftWHIR multi-root proof across all `U` unique tables.
    pub lift_proof: whir::LiftMultiRootProof<F, E, O>,
}

/// OTP-blinded HVZK (`z_IP = 0`) deferred multi-stage plain WHIR opening proof:
/// every `cross_evals` entry plus the ZK opening mask claim is blinded with a fresh OTP
/// in `aux_mask`, linked via `sigma_otp`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeferredPlainBlindedMultiMatrixProof<F, E, O> {
    /// OTP-blinded cross-stage scalar evaluations (`cross_eval + r_cross`).
    pub masked_cross_evals: Vec<E>,
    /// Combined OTP `eta^U * r_M_role2 + sum_{u<U} eta^u * claim_otp[u]` (100% uniform).
    pub sigma_otp: E,
    /// Single blinded shared multi-root plain WHIR proof across all `U` unique tables.
    pub shared_proof: whir::SharedMultiRootProof<F, E, O>,
}

/// Multi-root opening proof sharing one ordered query list across `R` commitments,
/// or folding multiple deferred stages across `U` unique commitments into one opening.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MultiRootProof<F, E, O> {
    /// Small-table batched plain WHIR proof across all `R` commitments (1 WHIR proof + PoW).
    Plain(whir::SharedMultiRootProof<F, E, O>),
    /// Large-table batched LiftWHIR proof across all `R` commitments.
    Lifted(LiftMultiMatrixProof<F, E, O>),
    /// Small-table deferred multi-stage plain WHIR proof across all `U` unique commitments.
    DeferredPlain(DeferredPlainMultiMatrixProof<F, E, O>),
    /// Large-table deferred multi-stage LiftWHIR proof across all `U` unique commitments.
    DeferredLifted(DeferredLiftMultiMatrixProof<F, E, O>),
    /// Small-table OTP-blinded HVZK (`z_IP = 0`) deferred multi-stage plain WHIR proof.
    DeferredPlainBlinded(DeferredPlainBlindedMultiMatrixProof<F, E, O>),
    /// Large-table OTP-blinded HVZK (`z_IP = 0`) deferred multi-stage LiftWHIR proof.
    DeferredLiftedBlinded(DeferredLiftBlindedMultiMatrixProof<F, E, O>),
    /// Sparse degree-2 sumcheck common-point reduction for `Lifted` WHIR (ePrint 2026/2878 §7).
    BatchFold(BatchFoldProof<F, E, O>),
    /// Full-Transcript HVZK sparse degree-2 sumcheck common-point reduction for ZK `Lifted` WHIR.
    ZkBatchFold(ZkBatchFoldProof<F, E, O>),
    /// Sparse degree-2 sumcheck common-point reduction for `Plain` WHIR (e.g., Role-2 key-switch).
    PlainBatchFold(PlainBatchFoldProof<F, E, O>),
}

/// Serialized WHIR or LiftWHIR opening proof (used for both single and batched openings).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Proof<F, E, O> {
    /// Standard WHIR proof (used for smaller tables `logical_vars < 12`).
    Plain(whir::Proof<F, E, O>),
    /// LiftWHIR proof (`refs/2026-1561.pdf`, used for large tables `logical_vars >= 12`).
    Lifted(LiftMatrixProof<F, E, O>),
}

#[derive(Clone, Debug, Serialize)]
enum InnerParams<F, E> {
    Plain(whir::Parameters<F, E>),
    Lifted(whir::LiftParameters<F, E>),
}

/// Trusted logical geometry, field basis, and WHIR / LiftWHIR parameters.
#[derive(Clone, Debug, Serialize)]
pub struct Parameters<F, E> {
    logical_vars: usize,
    width: usize,
    lane_vars: usize,
    base_modulus: String,
    extension_degree: usize,
    basis_products: Vec<F>,
    /// When true, every committed polynomial (and every LiftWHIR row) is padded with an
    /// independent uniformly random half-space of equal length for Shamir-degree ZK blinding.
    zk_blinding: bool,
    inner: InnerParams<F, E>,
    // Omit the marker entirely for byte compatibility with existing parameters.
    #[serde(skip_serializing_if = "Option::is_none")]
    batchfold: Option<()>,
}

enum InnerState<F, E, H: Hash + Send + Sync> {
    Plain(whir::State<F, H>),
    Lifted(whir::LiftState<F, E, H>),
}

/// Retained prover state for a WHIR- or LiftWHIR-committed `PackedTable<F>`.
pub struct State<F, E, H: Hash + Send + Sync> {
    table: PackedTable<F>,
    inner: InnerState<F, E, H>,
    context: H::Output,
}

#[inline]
fn wrap_lift_slot<F, E, H: Hash + Send + Sync>(
    retained: (PackedTable<F>, whir::LiftState<F, E, H>),
    context: H::Output,
) -> State<F, E, H> {
    let (table, state) = retained;
    State {
        table,
        inner: InnerState::Lifted(state),
        context,
    }
}

impl<F: Field, E, H: Hash + Send + Sync> State<F, E, H> {
    /// Borrow the original logical table for prover-side algebra.
    pub fn table(&self) -> &PackedTable<F> {
        &self.table
    }
}

impl<F, E> Parameters<F, E>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
{
    /// Construct WHIR parameters for a `PackedTable<F>` of shape `(logical_vars, width)`.
    pub fn new(
        logical_vars: usize,
        width: usize,
        blowup: usize,
        initial_queries: usize,
    ) -> Result<Self, Error> {
        Self::new_with_lift_vars(
            logical_vars,
            width,
            DEFAULT_LIFT_VARS,
            blowup,
            initial_queries,
        )
    }

    /// Construct WHIR/LiftWHIR parameters with an explicit `lift_vars` row-split exponent.
    pub fn new_with_lift_vars(
        logical_vars: usize,
        width: usize,
        lift_vars: usize,
        blowup: usize,
        initial_queries: usize,
    ) -> Result<Self, Error> {
        if width == 0
            || width.checked_mul(width).is_none()
            || blowup < 2
            || !blowup.is_power_of_two()
            || initial_queries == 0
            || E::D == 0
        {
            return Err(Error("invalid WHIR matrix-weighted geometry"));
        }
        let lane_vars = width.next_power_of_two().ilog2() as usize;
        let total_vars = logical_vars
            .checked_add(lane_vars)
            .ok_or(Error("variable count overflow"))?
            .max(1);
        let inner = if lift_vars > 0 && logical_vars >= LIFT_MIN_LOGICAL_VARS {
            InnerParams::Lifted(whir::LiftParameters::<F, E>::new(
                total_vars,
                lift_vars,
                blowup,
                initial_queries,
            )?)
        } else {
            // Compact round-0 folding `k_0 = 2` (`block_size = 4`) cuts plain-WHIR
            // Role-2 `base_blocks` by 8x vs `k_0 = 5` and cuts Shamir ZK padding needs.
            let k0 = if total_vars >= 6 { 2 } else { 1 };
            InnerParams::Plain(whir::Parameters::<F, E>::with_first_folding(
                total_vars,
                blowup,
                initial_queries,
                k0,
                3,
                6,
            )?)
        };

        let basis: Vec<E> = (0..E::D)
            .map(|i| E::from_base_fn(|j| if i == j { F::one() } else { F::zero() }))
            .collect();
        let basis_products = basis
            .iter()
            .flat_map(|a| {
                basis.iter().flat_map(move |b| {
                    (*a * *b)
                        .as_base_slice()
                        .iter()
                        .map(|v| v.canonicalized())
                        .collect::<Vec<_>>()
                })
            })
            .collect();

        Ok(Self {
            logical_vars,
            width,
            lane_vars,
            base_modulus: F::MODULUS_VALUE.to_string(),
            extension_degree: E::D,
            basis_products,
            zk_blinding: false,
            inner,
            batchfold: None,
        })
    }

    pub(crate) fn enable_batchfold(&mut self) -> Result<(), Error> {
        if !matches!(self.inner, InnerParams::Lifted(_)) {
            return Err(Error("BatchFold requires LiftWHIR"));
        }
        self.batchfold = Some(());
        Ok(())
    }

    pub(crate) fn enable_any_batchfold(&mut self) -> Result<(), Error> {
        self.batchfold = Some(());
        Ok(())
    }

    /// Enable width-1 (`k_0 = 0`, `block_size = 1`) direct base-field column/leaf openings in
    /// Round 0, halving LiftWHIR `column_values` and shrinking Plain WHIR `base_blocks` by 4x.
    pub fn enable_unit_columns(&mut self) -> Result<(), Error> {
        if self.zk_blinding {
            return Err(Error("unit-column WHIR requires non-hiding profile"));
        }
        match &mut self.inner {
            InnerParams::Lifted(lp) => {
                *lp = lp.clone().with_unit_columns()?;
            }
            InnerParams::Plain(p) => {
                if p.num_vars > 6 {
                    let pow_bits = p.pow_bits;
                    let beep_samples = p.beep_samples;
                    *p = whir::Parameters::<F, E>::with_first_folding(
                        p.num_vars,
                        p.blowup,
                        p.queries[0],
                        0,
                        3,
                        6,
                    )?
                    .with_pow_bits(pow_bits)?
                    .with_beep_samples(beep_samples)?;
                }
            }
        }
        Ok(())
    }

    /// Enable BEEP (`refs/2026-2930.pdf`) `m`-sample unbatched DEEP folding on this WHIR / LiftWHIR
    /// role (`0` disables, `>= 2` enables `m` simultaneous DEEP samples per round, e.g. `m = 5`).
    /// Supported for both non-hiding and VEIL/CFW26 ZK-blinded profiles!
    pub fn enable_beep_samples(&mut self, beep_samples: usize) -> Result<(), Error> {
        match &mut self.inner {
            InnerParams::Lifted(lp) => {
                *lp = lp.clone().with_beep_samples(beep_samples)?;
            }
            InnerParams::Plain(p) => {
                *p = p.clone().with_beep_samples(beep_samples)?;
            }
        }
        Ok(())
    }

    /// Enable zero-knowledge blinding:
    /// - For large `Lifted` tables (`logical_vars >= 12`): VEIL (`2026-683.pdf` Sec. 1.2) +
    ///   CFW26 (`2026-391.pdf` Lemma 3.29) `q`-query ZK-RS tail blinding (`q <= 4096`) + fresh
    ///   1-row VEIL mask at opening time (**0% NTT/Merkle doubling!**).
    /// - For small `Plain` tables (`logical_vars < 12`): Shamir-degree half-space blinding.
    pub fn with_zk_blinding(mut self, enabled: bool) -> Result<Self, Error> {
        if self.zk_blinding == enabled {
            return Ok(self);
        }
        let pow_bits = self.whir().pow_bits;
        let blowup = self.whir().blowup;
        let initial_queries = self.whir().queries[0];
        let base_total_vars = self
            .logical_vars
            .checked_add(self.lane_vars)
            .ok_or(Error("variable count overflow"))?
            .max(1);
        let existing_lift_vars = match &self.inner {
            InnerParams::Lifted(lp) => lp.lift_vars,
            InnerParams::Plain(_) => DEFAULT_LIFT_VARS,
        };
        let mut inner = if self.logical_vars >= LIFT_MIN_LOGICAL_VARS {
            let mut lp = whir::LiftParameters::<F, E>::new(
                base_total_vars,
                existing_lift_vars,
                blowup,
                initial_queries,
            )?;
            if enabled {
                // Exact Shamir q-query hiding budget (`q = t_0 * 2^{k_0} + max(2*D, 16)`):
                // covers both `t_0 * 2^{k_0}` RS queries and 2-round DEEP OOD DoF.
                let k0 = lp.inner.folding_factors[0];
                let q = lp.inner.queries[0] * (1usize << k0) + (2 * E::D).max(16);
                lp = lp.with_zk_tail(q)?;
            }
            InnerParams::Lifted(lp)
        } else if enabled {
            // Shamir-safe plain ZK WHIR (`k_0 = 2`, `R = 2^{padded_vars} - 2^{base_total_vars} >= t_0 * 4 + 64`).
            InnerParams::Plain(whir::Parameters::<F, E>::new_zk(
                base_total_vars,
                blowup,
                initial_queries,
                pow_bits,
            )?)
        } else {
            let k0 = if base_total_vars >= 6 { 2 } else { 1 };
            InnerParams::Plain(whir::Parameters::<F, E>::with_first_folding(
                base_total_vars,
                blowup,
                initial_queries,
                k0,
                3,
                6,
            )?)
        };
        if pow_bits > 0 {
            inner = match inner {
                InnerParams::Plain(p) => InnerParams::Plain(p.with_pow_bits(pow_bits)?),
                InnerParams::Lifted(lp) => InnerParams::Lifted(lp.with_pow_bits(pow_bits)?),
            };
        }
        self.zk_blinding = enabled;
        self.inner = inner;
        Ok(self)
    }

    /// Whether per-row half-space zero-knowledge blinding is active.
    pub fn zk_blinding(&self) -> bool {
        self.zk_blinding
    }

    /// Derive a new WHIR/LiftWHIR parameter set with `extra_vars` additional logical variables
    /// (`logical_vars + extra_vars`), preserving width, blowup, initial queries, PoW bits,
    /// unit-column mode (`k_0 = 0`), BatchFold mode, and ZK blinding for Protocol-18 hypercube
    /// gate-stacking.
    pub fn with_extra_logical_vars(&self, extra_vars: usize) -> Result<Self, Error> {
        if extra_vars == 0 {
            return Ok(self.clone());
        }
        let new_logical = self
            .logical_vars
            .checked_add(extra_vars)
            .ok_or(Error("extra logical_vars overflow"))?;
        let blowup = self.whir().blowup;
        let initial_queries = self.whir().queries[0];
        let pow_bits = self.whir().pow_bits;
        let beep_samples = self.whir().beep_samples;
        let unit_cols = self.whir().folding_factors.first() == Some(&0);
        let new_total = new_logical
            .checked_add(self.lane_vars)
            .ok_or(Error("variable count overflow"))?;
        // Cap inner LiftWHIR row variables at 22 so K=32/64 stacked tables grow `lift_vars`
        // (`4` at K=32, `5` at K=64) instead of creating L3-thrashing 2^27-2^28 Merkle trees
        // (cuts K=64 Merkle RAM by 4x and unlocks B=16 inside 62 GiB RAM!).
        const MAX_STACKED_INNER_VARS: usize = 22;
        let lift_vars =
            if matches!(self.inner, InnerParams::Plain(_)) && !self.zk_blinding && new_total <= 20 {
                // Keep stacked small-table roles (e.g. v18 Role-2 KS `num_vars = 11..18`) in
                // Plain WHIR (`1` row/table instead of `8` LiftWHIR rows/table -> 8x smaller Round 0).
                0
            } else {
                new_total
                    .saturating_sub(MAX_STACKED_INNER_VARS)
                    .max(DEFAULT_LIFT_VARS)
            };
        let mut out =
            Self::new_with_lift_vars(new_logical, self.width, lift_vars, blowup, initial_queries)?;
        if pow_bits > 0 {
            out = out.with_pow_bits(pow_bits)?;
        }
        if self.zk_blinding {
            out = out.with_zk_blinding(true)?;
            if self.batchfold.is_some() && matches!(out.inner, InnerParams::Lifted(_)) {
                out.enable_batchfold()?;
            }
            if beep_samples > 0 {
                out.enable_beep_samples(beep_samples)?;
            }
        } else {
            if self.batchfold.is_some() {
                out.enable_any_batchfold()?;
            }
            if unit_cols {
                out.enable_unit_columns()?;
            }
            if beep_samples > 0 {
                out.enable_beep_samples(beep_samples)?;
            }
        }
        Ok(out)
    }

    /// Enable per-round Fiat-Shamir PoW grinding (`pow_bits` leading zero bits on SHA-512).
    pub fn with_pow_bits(mut self, pow_bits: usize) -> Result<Self, Error> {
        self.inner = match self.inner {
            InnerParams::Plain(p) => InnerParams::Plain(p.with_pow_bits(pow_bits)?),
            InnerParams::Lifted(lp) => InnerParams::Lifted(lp.with_pow_bits(pow_bits)?),
        };
        Ok(self)
    }

    /// Logical Boolean cell variables.
    pub fn num_vars(&self) -> usize {
        self.logical_vars
    }

    /// Consecutive base-field lanes per Boolean cell.
    pub fn width(&self) -> usize {
        self.width
    }

    /// Underlying WHIR parameters (for lifted tables, the row-level WHIR schedule).
    pub fn whir(&self) -> &whir::Parameters<F, E> {
        match &self.inner {
            InnerParams::Plain(p) => p,
            InnerParams::Lifted(lp) => &lp.inner,
        }
    }

    /// Cryptographic digest binding backend, fields, basis, and WHIR schedule.
    pub fn context_digest<H: Hash>(&self) -> H::Output {
        let bytes = bincode::serde::encode_to_vec(
            &(b"HasteBoots matrix-weighted WHIR v1".as_slice(), self),
            bincode::config::standard(),
        )
        .expect("WHIR context serialization");
        let mut hasher = H::new();
        hasher.update_hash_value(&bytes);
        hasher.output_reset()
    }

    /// Build the physical evaluation vector for `table`, adding per-row uniform random
    /// half-space blinding when `self.zk_blinding` is enabled.
    fn encode_table_evals<R: Rng + CryptoRng>(
        &self,
        canon_vals: &[F],
        rng: Option<&mut R>,
    ) -> Result<Vec<F>, Error> {
        use rand::{SeedableRng, rngs::StdRng};

        let padded_lanes = 1usize << self.lane_vars;
        let num_cells = 1usize << self.logical_vars;
        let raw_evals = if self.width == padded_lanes
            && num_cells.checked_mul(padded_lanes) == Some(canon_vals.len())
        {
            canon_vals.to_vec()
        } else {
            lift_pad_cells(canon_vals, num_cells, self.width, padded_lanes, F::zero())
                .ok_or(Error("WHIR table padding dimensions"))?
        };
        if !self.zk_blinding {
            return Ok(raw_evals);
        }
        match &self.inner {
            InnerParams::Plain(p) => {
                let rng = rng.ok_or(Error("zk_blinding requires a cryptographic RNG"))?;
                let full_len = 1usize << p.num_vars;
                let raw_len = raw_evals.len();
                if full_len <= raw_len {
                    return Err(Error("plain ZK WHIR padded domain too small"));
                }
                let rand_suffix = full_len - raw_len;
                let mut base_seed = [0u8; 32];
                rng.fill_bytes(&mut base_seed);
                let mut out = Vec::with_capacity(full_len);
                out.extend_from_slice(&raw_evals);
                let mut local_rng = StdRng::from_seed(base_seed);
                for _ in 0..rand_suffix {
                    out.push(F::random(&mut local_rng));
                }
                Ok(out)
            }
            InnerParams::Lifted(_) => {
                // VEIL/CFW26 zero-overhead ZK-RS tail blinding happens inside `lift_commit_with_rng`
                // / `lift_commit_group_with_rng` with 0% row doubling.
                Ok(raw_evals)
            }
        }
    }

    /// Commit a `PackedTable<F>` into a base-field WHIR or LiftWHIR RS oracle (non-blinded).
    pub fn commit<H: Hash + Send + Sync>(
        &self,
        table: &PackedTable<F>,
    ) -> Result<(Commitment<H::Output>, State<F, E, H>), Error> {
        self.commit_with_rng::<H, rand::rngs::StdRng>(table, None)
    }

    /// Commit a `PackedTable<F>` with optional cryptographic RNG for ZK half-space blinding.
    pub fn commit_with_rng<H: Hash + Send + Sync, R: Rng + CryptoRng>(
        &self,
        table: &PackedTable<F>,
        rng: Option<&mut R>,
    ) -> Result<(Commitment<H::Output>, State<F, E, H>), Error> {
        table.validate().map_err(|_| Error("source table shape"))?;
        if table.num_vars() != self.logical_vars || table.width() != self.width {
            return Err(Error("source table shape mismatch"));
        }
        let canon_vals: Vec<F> = {
            use rayon::prelude::*;
            if table.values().len() >= 4096 {
                table.values().par_iter().map(|v| v.canonicalized()).collect()
            } else {
                table.values().iter().map(|v| v.canonicalized()).collect()
            }
        };
        let (comm, inner) = match &self.inner {
            InnerParams::Plain(p) => {
                let evals = self.encode_table_evals(&canon_vals, rng)?;
                let (c, s) = whir::commit::<F, E, H>(p, evals)?;
                (c, InnerState::Plain(s))
            }
            InnerParams::Lifted(lp) => {
                let evals = self.encode_table_evals::<R>(&canon_vals, None)?;
                let (c, s) = whir::lift_commit_with_rng::<F, E, H, R>(lp, evals, rng)?;
                (c, InnerState::Lifted(s))
            }
        };
        let table = PackedTable::new(self.logical_vars, self.width, canon_vals)
            .map_err(|_| Error("source table canonicalization"))?;
        Ok((
            Commitment { root: comm.root },
            State {
                table,
                inner,
                context: self.context_digest::<H>(),
            },
        ))
    }

    /// Commit a group of `PackedTable<F>` sharing `self` into ONE joint LiftWHIR SHA-512 Merkle tree
    /// (falls back to independent commits for small plain-WHIR tables).
    pub fn commit_group<H: Hash + Send + Sync>(
        &self,
        tables: &[PackedTable<F>],
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<State<F, E, H>>), Error> {
        self.commit_group_with_rng::<H, rand::rngs::StdRng>(tables, None)
    }

    /// Commit a group of `PackedTable<F>` with optional cryptographic RNG for ZK half-space blinding.
    pub fn commit_group_with_rng<H: Hash + Send + Sync, R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        mut rng: Option<&mut R>,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<State<F, E, H>>), Error> {
        if tables.is_empty() {
            return Err(Error("empty group commit"));
        }
        match &self.inner {
            InnerParams::Plain(p) => {
                let mut canon_tables = Vec::with_capacity(tables.len());
                let mut evals_list = Vec::with_capacity(tables.len());
                for table in tables {
                    table.validate().map_err(|_| Error("source table shape"))?;
                    if table.num_vars() != self.logical_vars || table.width() != self.width {
                        return Err(Error("source table shape mismatch"));
                    }
                    let canon_vals: Vec<F> =
                        table.values().iter().map(|v| v.canonicalized()).collect();
                    let evals = self.encode_table_evals(&canon_vals, rng.as_deref_mut())?;
                    let ct = PackedTable::new(self.logical_vars, self.width, canon_vals)
                        .map_err(|_| Error("source table canonicalization"))?;
                    canon_tables.push(ct);
                    evals_list.push(evals);
                }
                let (whir_comms, whir_states) =
                    whir::commit_group::<F, E, H>(p, evals_list)?;
                let context = self.context_digest::<H>();
                let comms = whir_comms
                    .into_iter()
                    .map(|c| Commitment { root: c.root })
                    .collect();
                let states = canon_tables
                    .into_iter()
                    .zip(whir_states)
                    .map(|(table, s)| State {
                        table,
                        inner: InnerState::Plain(s),
                        context,
                    })
                    .collect();
                Ok((comms, states))
            }
            InnerParams::Lifted(lp) => {
                use rayon::prelude::*;
                let mut prepared = Vec::with_capacity(tables.len());
                for table in tables {
                    table.validate().map_err(|_| Error("source table shape"))?;
                    if table.num_vars() != self.logical_vars || table.width() != self.width {
                        return Err(Error("source table shape mismatch"));
                    }
                    let canon_vals: Vec<F> = if table.values().len() >= 4096 {
                        table.values().par_iter().map(|v| v.canonicalized()).collect()
                    } else {
                        table.values().iter().map(|v| v.canonicalized()).collect()
                    };
                    let evals = self.encode_table_evals::<R>(&canon_vals, None)?;
                    let ct = PackedTable::new(self.logical_vars, self.width, canon_vals)
                        .map_err(|_| Error("source table canonicalization"))?;
                    prepared.push((ct, evals));
                }
                self.commit_lift_inputs::<H, R>(lp, prepared, rng)
            }
        }
    }

    fn commit_lift_inputs<H: Hash + Send + Sync, R: Rng + CryptoRng>(
        &self,
        lp: &whir::LiftParameters<F, E>,
        prepared: Vec<(PackedTable<F>, Vec<F>)>,
        rng: Option<&mut R>,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<State<F, E, H>>), Error> {
        let (whir_comms, retained) =
            whir::lift_commit_group_retaining::<F, E, H, R, _>(lp, prepared, rng)?;
        let context = self.context_digest::<H>();
        let comms = whir_comms
            .into_iter()
            .map(|c| Commitment { root: c.root })
            .collect();
        let states = retained
            .into_iter()
            .map(|retained| wrap_lift_slot::<F, E, H>(retained, context))
            .collect();
        Ok((comms, states))
    }

    /// Commit a group of `PackedTable<F>` into ONE joint LiftWHIR SHA-512 Merkle tree
    /// using explicit public `LiftRowLayout` templates (encoding only unique physical rows).
    pub fn commit_group_with_layouts_rng<H: Hash + Send + Sync, R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        layouts: &[whir::LiftRowLayout],
        rng: Option<&mut R>,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<State<F, E, H>>), Error> {
        if tables.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        if layouts.len() != tables.len() {
            return Err(Error("LiftWHIR layout count mismatch"));
        }
        match &self.inner {
            InnerParams::Plain(_) => self.commit_group_with_rng::<H, R>(tables, rng),
            InnerParams::Lifted(lp) => {
                use rayon::prelude::*;
                let row_len = 1usize << lp.inner.num_vars;
                let padded_lanes = 1usize << self.lane_vars;
                let cells = 1usize << self.logical_vars;
                let prepared = tables
                    .par_iter()
                    .zip(layouts.par_iter())
                    .map(|(table, layout)| {
                        if layout.logical_rows() != lp.num_rows {
                            return Err(Error("LiftWHIR layout logical row count mismatch"));
                        }
                        table.validate().map_err(|_| Error("source table shape"))?;
                        if table.num_vars() != self.logical_vars || table.width() != self.width {
                            return Err(Error("source table shape mismatch"));
                        }
                        let table = PackedTable::new(
                            self.logical_vars,
                            self.width,
                            canonical_entries(table.values()),
                        )
                        .map_err(|_| Error("source table canonicalization"))?;
                        prepare_lift_input(
                            table,
                            layout,
                            cells,
                            padded_lanes,
                            row_len,
                            &lift_zero_row,
                            &lift_equal_rows,
                        )
                        .map_err(LiftExtractError::error)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.commit_lift_inputs::<H, R>(lp, prepared, rng)
            }
        }
    }

    /// Commit an owned group of `PackedTable<F>` into ONE joint LiftWHIR Merkle tree
    /// using public `LiftRowLayout` templates, canonicalizing in place with zero full-table clones.
    pub fn commit_group_with_layouts_owned_rng<H: Hash + Send + Sync, R: Rng + CryptoRng>(
        &self,
        tables: Vec<PackedTable<F>>,
        layouts: &[whir::LiftRowLayout],
        rng: Option<&mut R>,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<State<F, E, H>>), Error> {
        if tables.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        if layouts.len() != tables.len() {
            return Err(Error("LiftWHIR layout count mismatch"));
        }
        match &self.inner {
            InnerParams::Plain(_) => self.commit_group_with_rng::<H, R>(&tables, rng),
            InnerParams::Lifted(lp) => {
                use rayon::prelude::*;
                let row_len = 1usize << lp.inner.num_vars;
                let padded_lanes = 1usize << self.lane_vars;
                let cells = 1usize << self.logical_vars;
                let prepared = tables
                    .into_par_iter()
                    .zip(layouts.par_iter())
                    .map(|(mut table, layout)| {
                        if layout.logical_rows() != lp.num_rows {
                            return Err(Error("LiftWHIR layout logical row count mismatch"));
                        }
                        table.validate().map_err(|_| Error("source table shape"))?;
                        if table.num_vars() != self.logical_vars || table.width() != self.width {
                            return Err(Error("source table shape mismatch"));
                        }
                        table.canonicalize_in_place();
                        prepare_lift_input(
                            table,
                            layout,
                            cells,
                            padded_lanes,
                            row_len,
                            &lift_zero_row,
                            &lift_equal_rows,
                        )
                        .map_err(LiftExtractError::error)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.commit_lift_inputs::<H, R>(lp, prepared, rng)
            }
        }
    }

    fn canonical_queries(
        &self,
        queries: &[Vec<MatrixPair<F>>],
    ) -> Result<Vec<Vec<MatrixPair<F>>>, Error> {
        if queries.is_empty() {
            return Err(Error("ordered query count"));
        }
        map_queries(queries, |query| {
            if query.len() != self.logical_vars {
                return Err(Error("ordered query shape"));
            }
            map_queries(query, |pair| match pair.canonical_pair(self.width) {
                Some(canonical) => Ok(canonical),
                None => Err(Error("ordered matrix shape")),
            })
        })
    }

    fn canonical_values(&self, count: usize, values: &[Vec<F>]) -> Result<Vec<Vec<F>>, Error> {
        if values.len() != count {
            return Err(Error("ordered query count"));
        }
        map_queries(values, |value| {
            if value.len() != self.width {
                return Err(Error("ordered query shape"));
            }
            Ok(canonical_entries(value))
        })
    }

    fn canonical_claims(
        &self,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<(Vec<Vec<MatrixPair<F>>>, Vec<Vec<F>>), Error> {
        let queries = self.canonical_queries(queries)?;
        let values = self.canonical_values(queries.len(), values)?;
        Ok((queries, values))
    }

    // Table values differ, but every table in a stage uses the same queries.
    fn canonical_stage_queries(
        &self,
        stages: &[DeferredStageClaim<F>],
    ) -> Result<Vec<Vec<Vec<MatrixPair<F>>>>, Error> {
        map_queries(stages, |stage| self.canonical_queries(&stage.queries))
    }

    fn begin_multi_transcript<H: Hash>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[H::Output],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        context: H::Output,
    ) -> Transcript<E> {
        parent.append_message(
            b"HasteBoots matrix-weighted WHIR multi-root claims v1",
            &(context, roots, queries, values_per_root),
        );
        if parent.is_classical() {
            return parent
                .fork_classical_extension::<F, E>(
                    b"classical matrix-weighted WHIR multi-root child v1",
                    b"matrix-weighted WHIR multi-root PCS",
                )
                .expect("classical WHIR multi-root parent");
        }
        let mut seed = [0u8; 32];
        parent.get_challenge_bytes(b"matrix-weighted WHIR multi-root child seed v1", &mut seed);
        let mut child = Transcript::new_direct_extension::<F>();
        child.append_message(
            b"matrix-weighted WHIR multi-root child v1",
            &(seed, context, roots, queries, values_per_root),
        );
        child
    }

    fn begin_transcript<H: Hash>(
        &self,
        parent: &mut Transcript<F>,
        root: &H::Output,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        context: H::Output,
    ) -> Transcript<E> {
        parent.append_message(
            b"HasteBoots matrix-weighted WHIR claims v1",
            &(context, root, queries, values),
        );
        if parent.is_classical() {
            return parent
                .fork_classical_extension::<F, E>(
                    b"classical matrix-weighted WHIR child v1",
                    b"matrix-weighted WHIR PCS",
                )
                .expect("classical WHIR parent");
        }
        let mut seed = [0u8; 32];
        parent.get_challenge_bytes(b"matrix-weighted WHIR child seed v1", &mut seed);
        let mut child = Transcript::new_direct_extension::<F>();
        child.append_message(
            b"matrix-weighted WHIR child v1",
            &(context, root, queries, values, seed),
        );
        child
    }

    /// Build the prover's combined weight table `w_0[0..2^{target_total_vars}]` and scalar claim
    /// for Construction 5.5 batching with challenge `gamma`.
    ///
    /// Uses flat ping-pong buffers, scalar-matrix fast paths, and `rayon` parallelism.
    fn build_batched_weights_for(
        &self,
        target_logical_vars: usize,
        target_total_vars: usize,
        queries: &[&[MatrixPair<F>]],
        values: &[Vec<F>],
        gamma: E,
    ) -> (Vec<E>, E) {
        use rayon::prelude::*;
        let total_len = 1usize << target_total_vars;
        let padded_lanes = 1usize << self.lane_vars;
        let num_cells = 1usize << target_logical_vars;
        let w = self.width;
        if queries.is_empty() {
            return (vec![E::zero(); total_len], E::zero());
        }
        let mut common_prefix = target_logical_vars;
        for q in &queries[1..] {
            common_prefix = common_prefix.min(
                queries[0]
                    .iter()
                    .zip(q.iter())
                    .take_while(|(a, b)| a == b)
                    .count(),
            );
        }

        let expand_step = |pair: &MatrixPair<F>, cells: usize, src: &[E], dst: &mut [E]| {
            expand_extension_rows(pair, w, cells, src, dst);
        };

        let seed = |values: &[F], dst: &mut [E], power: E, claim: E| {
            batch_seed_into(
                values,
                dst,
                w,
                power,
                claim,
                gamma,
                |x, c| x * c,
                |x, y| x + y,
                |x, y| x * y,
            )
        };
        let mut total_claim = E::zero();
        let mut gamma_pow = E::one();
        let suffix_cells = 1usize << (target_logical_vars - common_prefix);
        let mut buf_a = vec![E::zero(); num_cells * w];
        let mut buf_b = vec![E::zero(); num_cells * w];

        // Expand each query over its unshared suffix and sum into `acc_buf` (size `suffix_cells * w`).
        if queries.len() == 1 {
            (_, total_claim) = seed(&values[0], &mut buf_a, gamma_pow, total_claim);
            let cur_cells = expand_weight_query(
                queries[0],
                w,
                1usize,
                &mut buf_a,
                &mut buf_b,
                expand_step,
            );
            debug_assert_eq!(cur_cells, num_cells);
        } else {
            let mut acc_buf = vec![E::zero(); suffix_cells * w];
            for (query, value) in queries.iter().zip(values) {
                (gamma_pow, total_claim) = seed(value, &mut buf_a, gamma_pow, total_claim);
                let cur_cells = expand_weight_query(
                    &query[common_prefix..],
                    w,
                    1usize,
                    &mut buf_a,
                    &mut buf_b,
                    expand_step,
                );
                debug_assert_eq!(cur_cells, suffix_cells);
                for (dst, &src) in acc_buf.iter_mut().zip(&buf_a[..suffix_cells * w]) {
                    *dst += src;
                }
            }
            buf_a[..suffix_cells * w].copy_from_slice(&acc_buf);
            let cur_cells = expand_weight_query(
                &queries[0][..common_prefix],
                w,
                suffix_cells,
                &mut buf_a,
                &mut buf_b,
                expand_step,
            );
            debug_assert_eq!(cur_cells, num_cells);
        }

        if w == padded_lanes && total_len == num_cells * w {
            return (buf_a, total_claim);
        }
        let mut weight_table = vec![E::zero(); total_len];
        let active_len = num_cells * padded_lanes;
        if num_cells >= 4096 {
            weight_table[..active_len]
                .par_chunks_exact_mut(padded_lanes)
                .zip(buf_a.par_chunks_exact(w))
                .for_each(|(dst, row)| {
                    copy_weight_lane(dst, row);
                });
        } else {
            for (dst, row) in weight_table[..active_len]
                .chunks_exact_mut(padded_lanes)
                .zip(buf_a.chunks_exact(w))
            {
                copy_weight_lane(dst, row);
            }
        }
        (weight_table, total_claim)
    }

    /// Verifier-side evaluation of `[w_0(all_alphas, b) for b in {0,1}^{m_M}]`
    /// in `O(q * (n + 2^{m_M}) * W^2)` operations, with optional Virtual-NTT `poly_size`.
    fn eval_batched_weights_on_final_cube_for(
        &self,
        target_logical_vars: usize,
        target_total_vars: usize,
        m_final: usize,
        queries: &[&[MatrixPair<F>]],
        gamma: E,
        all_alphas: &[E],
    ) -> Result<Vec<E>, Error> {
        self.eval_batched_weights_on_final_cube_with_ntt(
            target_logical_vars,
            target_total_vars,
            m_final,
            queries,
            gamma,
            all_alphas,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_batched_weights_on_final_cube_with_ntt(
        &self,
        target_logical_vars: usize,
        target_total_vars: usize,
        m_final: usize,
        queries: &[&[MatrixPair<F>]],
        gamma: E,
        all_alphas: &[E],
        ntt_poly_size: Option<usize>,
    ) -> Result<Vec<E>, Error> {
        let final_len = 1usize << m_final;
        let mut out = vec![E::zero(); final_len];
        let mut gamma_pow = E::one();

        if let Some(poly_size) = ntt_poly_size {
            if !poly_size.is_power_of_two()
                || poly_size < self.width
                || self.width != (1usize << self.lane_vars)
            {
                return Err(Error("invalid Virtual-NTT polynomial block size"));
            }
            let log_poly = poly_size.ilog2() as usize;
            let cells_per_poly = poly_size / self.width;
            let low_vars = cells_per_poly.ilog2() as usize;
            if target_logical_vars < low_vars {
                return Err(Error("Virtual-NTT polynomial size exceeds table row size"));
            }
            if all_alphas.len() >= log_poly {
                let poly_alphas = &all_alphas[..log_poly];
                let cell_prefix_alphas = &all_alphas[self.lane_vars..];
                let cell_prefix_len = cell_prefix_alphas.len().min(target_logical_vars);
                // <NTT^T(W_p), eq(poly_alphas)> = <W_p, NTT(eq(poly_alphas))>.
                let mut ntt_eq = build_eq_vec(poly_alphas, poly_size);
                ntt_forward_ext::<F, E>(poly_size, &mut ntt_eq)?;

                for query in queries {
                    let mut u = Vec::with_capacity(self.width);
                    for _ in 0..self.width {
                        u.push(gamma_pow);
                        gamma_pow *= gamma;
                    }
                    // Fold `ntt_eq` (`cells_per_poly` cells of width `W`) via `query[0..low_vars]`.
                    let mut right = fold_ext_cells_with_pairs(&ntt_eq, self.width, &query[..low_vars]);
                    // Fold remaining prefix cell variables `low_vars..cell_prefix_len`.
                    for j in low_vars..cell_prefix_len {
                        right = combined_matrix_mul_col(&query[j], cell_prefix_alphas[j], &right);
                    }
                    // Expand remaining cell variables (`cell_prefix_len..target_logical_vars`) over `{0,1}`.
                    let mut rows: Vec<Vec<E>> = vec![u];
                    for pair in query[cell_prefix_len..].iter().rev() {
                        let mut next = Vec::with_capacity(rows.len() * 2);
                        for row in &rows {
                            next.push(row_mul_base_matrix(row, &pair.zero));
                            next.push(row_mul_base_matrix(row, &pair.one));
                        }
                        rows = next;
                    }
                    for (b, row) in rows.iter().enumerate() {
                        if b < final_len {
                            let mut dot = E::zero();
                            for (&a, &c) in row.iter().zip(&right) {
                                dot += a * c;
                            }
                            out[b] += dot;
                        }
                    }
                }
                if self.zk_blinding && cell_prefix_alphas.len() > target_logical_vars {
                    let mut scale = E::one();
                    for &a in &cell_prefix_alphas[target_logical_vars..] {
                        scale *= E::one() - a;
                    }
                    for v in &mut out {
                        *v *= scale;
                    }
                }
                return Ok(out);
            } else {
                // Small-table fallback when `all_alphas.len() < log2(poly_size)`.
                let (mut full_w, _) = self.build_batched_weights_for(
                    target_logical_vars,
                    target_total_vars,
                    queries,
                    &vec![vec![F::zero(); self.width]; queries.len()],
                    gamma,
                );
                apply_ntt_transpose_to_weights::<F, E>(poly_size, &mut full_w)?;
                let mut cur = full_w;
                for &a in all_alphas {
                    let half = cur.len() / 2;
                    for i in 0..half {
                        cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                    }
                    cur.truncate(half);
                }
                out.copy_from_slice(&cur);
                return Ok(out);
            }
        }

        if all_alphas.len() >= self.lane_vars {
            let lane_alphas = &all_alphas[..self.lane_vars];
            let cell_prefix_alphas = &all_alphas[self.lane_vars..];
            // Precompute eq(bits(l), lane_alphas) for l in 0..width.
            let lane_eq = build_eq_vec(lane_alphas, self.width);
            let cell_prefix_len = cell_prefix_alphas.len().min(target_logical_vars);

            for query in queries {
                let mut u = Vec::with_capacity(self.width);
                for _ in 0..self.width {
                    u.push(gamma_pow);
                    gamma_pow *= gamma;
                }
                // Fold prefix cell variables 0..cell_prefix_len from the right.
                let mut right = lane_eq.clone();
                for (j, &r_j) in cell_prefix_alphas[..cell_prefix_len].iter().enumerate() {
                    right = combined_matrix_mul_col(&query[j], r_j, &right);
                }
                // Expand remaining cell variables (cell_prefix_len..target_logical_vars) over {0,1}.
                let mut rows: Vec<Vec<E>> = vec![u];
                for pair in query[cell_prefix_len..].iter().rev() {
                    let mut next = Vec::with_capacity(rows.len() * 2);
                    for row in &rows {
                        next.push(row_mul_base_matrix(row, &pair.zero));
                        next.push(row_mul_base_matrix(row, &pair.one));
                    }
                    rows = next;
                }
                for (b, row) in rows.iter().enumerate() {
                    if b < final_len {
                        let mut dot = E::zero();
                        for (&a, &c) in row.iter().zip(&right) {
                            dot += a * c;
                        }
                        out[b] += dot;
                    }
                }
            }
            if self.zk_blinding && cell_prefix_alphas.len() > target_logical_vars {
                let mut scale = E::one();
                for &a in &cell_prefix_alphas[target_logical_vars..] {
                    scale *= E::one() - a;
                }
                for v in &mut out {
                    *v *= scale;
                }
            }
        } else {
            // Small-table fallback when m_0 - m_M < lane_vars.
            let (full_w, _) = self.build_batched_weights_for(
                target_logical_vars,
                target_total_vars,
                queries,
                &vec![vec![F::zero(); self.width]; queries.len()],
                gamma,
            );
            let mut cur = full_w;
            for &a in all_alphas {
                let half = cur.len() / 2;
                for i in 0..half {
                    cur[i] = cur[2 * i] + a * (cur[2 * i + 1] - cur[2 * i]);
                }
                cur.truncate(half);
            }
            out.copy_from_slice(&cur);
        }

        Ok(out)
    }

    /// Open multiple ordered matrix-weighted queries against one WHIR / LiftWHIR commitment.
    pub fn open_many<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &State<F, E, H>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Proof<F, E, H::Output>, Error> {
        let (queries, values) = self.canonical_claims(queries, values)?;
        let context = self.context_digest::<H>();
        if state.context != context {
            return Err(Error("source context or root mismatch"));
        }
        match (&self.inner, &state.inner) {
            (InnerParams::Plain(p), InnerState::Plain(st)) => {
                if st.bound_root != root.root {
                    return Err(Error("source context or root mismatch"));
                }
                let mut child =
                    self.begin_transcript::<H>(parent, &root.root, &queries, &values, context);
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");
                let q_refs: Vec<&[MatrixPair<F>]> = queries.iter().map(|q| q.as_slice()).collect();
                let (weight_table, claim) = self.build_batched_weights_for(
                    self.logical_vars,
                    p.num_vars,
                    &q_refs,
                    &values,
                    gamma,
                );
                {
                    use rayon::prelude::*;
                    let actual: E = st
                        .evals
                        .par_iter()
                        .zip(weight_table.par_iter())
                        .map(|(&f, &w)| w * f)
                        .reduce(E::zero, |a, b| a + b);
                    if actual != claim {
                        return Err(Error("false ordered source claim"));
                    }
                }
                let proof = whir::prove::<F, E, H>(p, &mut child, st, weight_table, claim)?;
                Ok(Proof::Plain(proof))
            }
            (InnerParams::Lifted(lp), InnerState::Lifted(st)) => {
                use rayon::prelude::*;
                if st.bound_root != root.root {
                    return Err(Error("source context or root mismatch"));
                }
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let row_cells = 1usize << row_logical_vars;
                let w = self.width;
                let table_vals = state.table.values();

                // Evaluate every `(query_idx, row)` pair in parallel directly from `table_vals`
                // without cloning row slices.
                let q_count = queries.len();
                let all_per_row: Vec<Vec<F>> = (0..q_count * num_rows)
                    .into_par_iter()
                    .map(|idx| {
                        let q_idx = idx / num_rows;
                        let r = idx % num_rows;
                        let low_q = &queries[q_idx][..row_logical_vars];
                        let start = r * row_cells * w;
                        PackedTable::evaluate_slice(
                            row_logical_vars,
                            w,
                            &table_vals[start..start + row_cells * w],
                            low_q,
                        )
                        .map_err(|_| Error("lift row evaluation"))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let row_evals: Vec<Vec<F>> = queries
                    .iter()
                    .zip(&values)
                    .enumerate()
                    .map(|(q_idx, (q, expected_v))| {
                        let high_q = &q[row_logical_vars..];
                        let mut flat = Vec::with_capacity(num_rows * w);
                        for row_v in &all_per_row[q_idx * num_rows..(q_idx + 1) * num_rows] {
                            flat.extend(row_v.iter().map(|x| x.canonicalized()));
                        }
                        let got = PackedTable::evaluate_slice(lift_vars, w, &flat, high_q)
                            .map_err(|_| Error("lift top evaluation"))?;
                        let got_canon: Vec<F> = got.into_iter().map(|x| x.canonicalized()).collect();
                        if got_canon != *expected_v {
                            return Err(Error("false ordered source claim"));
                        }
                        Ok(flat)
                    })
                    .collect::<Result<Vec<_>, _>>()?;

                let mut child =
                    self.begin_transcript::<H>(parent, &root.root, &queries, &values, context);
                child.append_message(b"LiftWHIR row evals v1", &row_evals);
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");

                // Compute per-row batched scalar claims `<U_i, row_weights>`.
                let mut row_eval_claims = vec![E::zero(); num_rows];
                let mut gamma_pow = E::one();
                for flat in &row_evals {
                    for l in 0..w {
                        for r in 0..num_rows {
                            row_eval_claims[r] += gamma_pow * flat[r * w + l];
                        }
                        gamma_pow *= gamma;
                    }
                }

                let low_q_refs: Vec<&[MatrixPair<F>]> =
                    queries.iter().map(|q| &q[..row_logical_vars]).collect();
                let zero_vals = vec![vec![F::zero(); w]; queries.len()];
                let (row_weights, _) = self.build_batched_weights_for(
                    row_logical_vars,
                    lp.inner.num_vars,
                    &low_q_refs,
                    &zero_vals,
                    gamma,
                );
                let lift_proof = whir::lift_prove::<F, E, H>(
                    lp,
                    &mut child,
                    st,
                    row_weights,
                    &row_eval_claims,
                )?;
                Ok(Proof::Lifted(LiftMatrixProof {
                    row_evals,
                    lift_proof,
                }))
            }
            _ => Err(Error("WHIR / LiftWHIR parameter-state mismatch")),
        }
    }

    /// Verify multiple ordered matrix-weighted queries against one WHIR / LiftWHIR commitment.
    pub fn verify_many<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Proof<F, E, H::Output>,
    ) -> Result<(), Error> {
        let (queries, values) = self.canonical_claims(queries, values)?;
        let context = self.context_digest::<H>();
        let mut child = self.begin_transcript::<H>(parent, &root.root, &queries, &values, context);
        let whir_comm = whir::Commitment { root: root.root };

        match (&self.inner, proof) {
            (InnerParams::Plain(p), Proof::Plain(inner_proof)) => {
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");
                let mut claim = E::zero();
                let mut gamma_pow = E::one();
                for value in &values {
                    for &v in value {
                        claim += gamma_pow * E::from_base(v);
                        gamma_pow *= gamma;
                    }
                }
                let q_refs: Vec<&[MatrixPair<F>]> = queries.iter().map(|q| q.as_slice()).collect();
                whir::verify::<F, E, H, _>(
                    p,
                    &mut child,
                    &whir_comm,
                    claim,
                    inner_proof,
                    |all_alphas| {
                        self.eval_batched_weights_on_final_cube_for(
                            self.logical_vars,
                            p.num_vars,
                            p.final_vars,
                            &q_refs,
                            gamma,
                            all_alphas,
                        )
                    },
                )
            }
            (InnerParams::Lifted(lp), Proof::Lifted(lifted)) => {
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let w = self.width;
                if lifted.row_evals.len() != queries.len() {
                    return Err(Error("unexpected LiftWHIR row_evals query count"));
                }
                let mut canon_row_evals = Vec::with_capacity(queries.len());
                for ((q, expected_v), raw_flat) in
                    queries.iter().zip(&values).zip(&lifted.row_evals)
                {
                    if raw_flat.len() != num_rows * w {
                        return Err(Error("unexpected LiftWHIR row_evals shape"));
                    }
                    let flat: Vec<F> = raw_flat.iter().map(|x| x.canonicalized()).collect();
                    let top = PackedTable::new(lift_vars, w, flat.clone())
                        .map_err(|_| Error("lift top table shape"))?;
                    let got = top
                        .evaluate(&q[row_logical_vars..])
                        .map_err(|_| Error("lift top evaluation"))?;
                    let got_canon: Vec<F> = got.into_iter().map(|x| x.canonicalized()).collect();
                    if got_canon != *expected_v {
                        return Err(Error("LiftWHIR top-level matrix evaluation check failed"));
                    }
                    canon_row_evals.push(flat);
                }

                child.append_message(b"LiftWHIR row evals v1", &canon_row_evals);
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");

                let mut row_eval_claims = vec![E::zero(); num_rows];
                let mut gamma_pow = E::one();
                for flat in &canon_row_evals {
                    for l in 0..w {
                        for r in 0..num_rows {
                            row_eval_claims[r] += gamma_pow * flat[r * w + l];
                        }
                        gamma_pow *= gamma;
                    }
                }

                let low_q_refs: Vec<&[MatrixPair<F>]> =
                    queries.iter().map(|q| &q[..row_logical_vars]).collect();
                whir::lift_verify::<F, E, H, _>(
                    lp,
                    &mut child,
                    &whir_comm,
                    &row_eval_claims,
                    &lifted.lift_proof,
                    |all_alphas| {
                        self.eval_batched_weights_on_final_cube_for(
                            row_logical_vars,
                            lp.inner.num_vars,
                            lp.inner.final_vars,
                            &low_q_refs,
                            gamma,
                            all_alphas,
                        )
                    },
                )
            }
            _ => Err(Error("WHIR / LiftWHIR proof variant mismatch")),
        }
    }

    /// Open the same ordered matrix-weighted query list across `R` commitments sharing `self`.
    pub fn open_multi_root<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&State<F, E, H>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<MultiRootProof<F, E, H::Output>, Error> {
        let num_tables = roots.len();
        if num_tables == 0 || states.len() != num_tables || values_per_root.len() != num_tables {
            return Err(Error("multi-root table count mismatch"));
        }
        match &self.inner {
            InnerParams::Plain(p) => {
                let context = self.context_digest::<H>();
                let canon_queries = self.canonical_queries(queries)?;
                let mut canon_values_per_root = Vec::with_capacity(num_tables);
                let mut plain_states = Vec::with_capacity(num_tables);
                let mut root_digests = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    if states[t].context != context {
                        return Err(Error("source context or root mismatch"));
                    }
                    let InnerState::Plain(st) = &states[t].inner else {
                        return Err(Error("WHIR / LiftWHIR parameter-state mismatch"));
                    };
                    if st.bound_root != roots[t].root {
                        return Err(Error("source context or root mismatch"));
                    }
                    let cv = self.canonical_values(canon_queries.len(), &values_per_root[t])?;
                    for (q, expected_v) in canon_queries.iter().zip(&cv) {
                        let got = states[t]
                            .table
                            .evaluate(q)
                            .map_err(|_| Error("plain multi-root evaluation"))?;
                        let got_canon: Vec<F> = got.into_iter().map(|x| x.canonicalized()).collect();
                        if got_canon != *expected_v {
                            return Err(Error("false ordered source claim"));
                        }
                    }
                    canon_values_per_root.push(cv);
                    plain_states.push(st);
                    root_digests.push(roots[t].root);
                }
                let mut child = self.begin_multi_transcript::<H>(
                    parent,
                    &root_digests,
                    &canon_queries,
                    &canon_values_per_root,
                    context,
                );
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");
                let mut claims = Vec::with_capacity(num_tables);
                for cv in &canon_values_per_root {
                    let mut claim = E::zero();
                    let mut gamma_pow = E::one();
                    for value in cv {
                        for &v in value {
                            claim += gamma_pow * E::from_base(v);
                            gamma_pow *= gamma;
                        }
                    }
                    claims.push(claim);
                }
                let q_refs: Vec<&[MatrixPair<F>]> =
                    canon_queries.iter().map(Vec::as_slice).collect();
                let zero_vals = vec![vec![F::zero(); self.width]; canon_queries.len()];
                let (weight_table, _) = self.build_batched_weights_for(
                    self.logical_vars,
                    p.num_vars,
                    &q_refs,
                    &zero_vals,
                    gamma,
                );
                let inner_proof = whir::prove_shared_multi_root::<F, E, H>(
                    p,
                    &mut child,
                    &plain_states,
                    weight_table,
                    &claims,
                )?;
                Ok(MultiRootProof::Plain(inner_proof))
            }
            InnerParams::Lifted(lp) => {
                use rayon::prelude::*;
                let context = self.context_digest::<H>();
                let canon_queries = self.canonical_queries(queries)?;
                let mut canon_values_per_root = Vec::with_capacity(num_tables);
                let mut lift_states = Vec::with_capacity(num_tables);
                let mut root_digests = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    if states[t].context != context {
                        return Err(Error("source context or root mismatch"));
                    }
                    let InnerState::Lifted(st) = &states[t].inner else {
                        return Err(Error("WHIR / LiftWHIR parameter-state mismatch"));
                    };
                    if st.bound_root != roots[t].root {
                        return Err(Error("source context or root mismatch"));
                    }
                    let cv = self.canonical_values(canon_queries.len(), &values_per_root[t])?;
                    canon_values_per_root.push(cv);
                    lift_states.push(st);
                    root_digests.push(roots[t].root);
                }
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let row_cells = 1usize << row_logical_vars;
                let w = self.width;
                let q_count = canon_queries.len();

                // Evaluate every `(table, query, row)` in parallel, factoring any shared
                // low-variable prefix once per `(table, row)` when present.
                let low_q_refs: Vec<&[MatrixPair<F>]> =
                    canon_queries.iter().map(|q| &q[..row_logical_vars]).collect();
                let mut common_low = if q_count > 1 { row_logical_vars } else { 0 };
                for q in low_q_refs.iter().skip(1) {
                    common_low = common_low.min(
                        low_q_refs[0]
                            .iter()
                            .zip(q.iter())
                            .take_while(|(a, b)| a == b)
                            .count(),
                    );
                }
                let table_slices: Vec<&[F]> = states.iter().map(|s| s.table.values()).collect();
                let all_per_row: Vec<Vec<F>> = if q_count > 1 && common_low > 0 {
                    let per_tr: Vec<Vec<Vec<F>>> = (0..num_tables * num_rows)
                        .into_par_iter()
                        .map(|tr| {
                            let t = tr / num_rows;
                            let r = tr % num_rows;
                            let start = r * row_cells * w;
                            PackedTable::evaluate_many_slices(
                                row_logical_vars,
                                w,
                                &table_slices[t][start..start + row_cells * w],
                                &low_q_refs,
                            )
                            .map_err(|_| Error("lift multi-root row evaluation"))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let mut flat = vec![Vec::new(); num_tables * q_count * num_rows];
                    for (tr, vals_for_q) in per_tr.into_iter().enumerate() {
                        let t = tr / num_rows;
                        let r = tr % num_rows;
                        for (q_idx, v) in vals_for_q.into_iter().enumerate() {
                            flat[(t * q_count + q_idx) * num_rows + r] = v;
                        }
                    }
                    flat
                } else {
                    (0..num_tables * q_count * num_rows)
                        .into_par_iter()
                        .map(|idx| {
                            let t = idx / (q_count * num_rows);
                            let rem = idx % (q_count * num_rows);
                            let q_idx = rem / num_rows;
                            let r = rem % num_rows;
                            let low_q = low_q_refs[q_idx];
                            let start = r * row_cells * w;
                            PackedTable::evaluate_slice(
                                row_logical_vars,
                                w,
                                &table_slices[t][start..start + row_cells * w],
                                low_q,
                            )
                            .map_err(|_| Error("lift multi-root row evaluation"))
                        })
                        .collect::<Result<Vec<_>, _>>()?
                };

                let mut row_evals: Vec<Vec<Vec<F>>> = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let mut per_q = Vec::with_capacity(q_count);
                    for q_idx in 0..q_count {
                        let base = (t * q_count + q_idx) * num_rows;
                        let mut flat = Vec::with_capacity(num_rows * w);
                        for row_v in &all_per_row[base..base + num_rows] {
                            flat.extend(row_v.iter().map(|x| x.canonicalized()));
                        }
                        let high_q = &canon_queries[q_idx][row_logical_vars..];
                        let got = PackedTable::evaluate_slice(lift_vars, w, &flat, high_q)
                            .map_err(|_| Error("lift multi-root top evaluation"))?;
                        let got_canon: Vec<F> = got.into_iter().map(|x| x.canonicalized()).collect();
                        if got_canon != canon_values_per_root[t][q_idx] {
                            return Err(Error("false ordered source claim"));
                        }
                        per_q.push(flat);
                    }
                    row_evals.push(per_q);
                }

                let mut child = self.begin_multi_transcript::<H>(
                    parent,
                    &root_digests,
                    &canon_queries,
                    &canon_values_per_root,
                    context,
                );
                child.append_message(b"LiftWHIR multi-root row evals v1", &row_evals);
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");

                let mut row_eval_claims: Vec<Vec<E>> = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let mut claims = vec![E::zero(); num_rows];
                    let mut gamma_pow = E::one();
                    for flat in &row_evals[t] {
                        for l in 0..w {
                            for r in 0..num_rows {
                                claims[r] += gamma_pow * flat[r * w + l];
                            }
                            gamma_pow *= gamma;
                        }
                    }
                    row_eval_claims.push(claims);
                }

                let low_q_refs: Vec<&[MatrixPair<F>]> =
                    canon_queries.iter().map(|q| &q[..row_logical_vars]).collect();
                let zero_vals = vec![vec![F::zero(); w]; q_count];
                let (row_weights, _) = self.build_batched_weights_for(
                    row_logical_vars,
                    lp.inner.num_vars,
                    &low_q_refs,
                    &zero_vals,
                    gamma,
                );
                let lift_proof = whir::lift_prove_multi_root::<F, E, H>(
                    lp,
                    &mut child,
                    &lift_states,
                    row_weights,
                    &row_eval_claims,
                )?;
                Ok(MultiRootProof::Lifted(LiftMultiMatrixProof {
                    row_evals,
                    lift_proof,
                }))
            }
        }
    }

    /// Verify the same ordered matrix-weighted query list across `R` commitments sharing `self`.
    pub fn verify_multi_root<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &MultiRootProof<F, E, H::Output>,
    ) -> Result<(), Error> {
        let num_tables = roots.len();
        if num_tables == 0 || values_per_root.len() != num_tables {
            return Err(Error("multi-root table count mismatch"));
        }
        match (&self.inner, proof) {
            (InnerParams::Plain(p), MultiRootProof::Plain(inner_proof)) => {
                let context = self.context_digest::<H>();
                let canon_queries = self.canonical_queries(queries)?;
                let mut canon_values_per_root = Vec::with_capacity(num_tables);
                let mut root_digests = Vec::with_capacity(num_tables);
                let mut whir_comms = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let cv = self.canonical_values(canon_queries.len(), &values_per_root[t])?;
                    canon_values_per_root.push(cv);
                    root_digests.push(roots[t].root);
                    whir_comms.push(whir::Commitment { root: roots[t].root });
                }
                let mut child = self.begin_multi_transcript::<H>(
                    parent,
                    &root_digests,
                    &canon_queries,
                    &canon_values_per_root,
                    context,
                );
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");
                let mut claims = Vec::with_capacity(num_tables);
                for cv in &canon_values_per_root {
                    let mut claim = E::zero();
                    let mut gamma_pow = E::one();
                    for value in cv {
                        for &v in value {
                            claim += gamma_pow * E::from_base(v);
                            gamma_pow *= gamma;
                        }
                    }
                    claims.push(claim);
                }
                let q_refs: Vec<&[MatrixPair<F>]> =
                    canon_queries.iter().map(Vec::as_slice).collect();
                whir::verify_shared_multi_root::<F, E, H, _>(
                    p,
                    &mut child,
                    &whir_comms,
                    &claims,
                    inner_proof,
                    |all_alphas| {
                        self.eval_batched_weights_on_final_cube_for(
                            self.logical_vars,
                            p.num_vars,
                            p.final_vars,
                            &q_refs,
                            gamma,
                            all_alphas,
                        )
                    },
                )
            }
            (InnerParams::Lifted(lp), MultiRootProof::Lifted(lifted)) => {
                let context = self.context_digest::<H>();
                let canon_queries = self.canonical_queries(queries)?;
                let mut canon_values_per_root = Vec::with_capacity(num_tables);
                let mut root_digests = Vec::with_capacity(num_tables);
                let mut whir_comms = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let cv = self.canonical_values(canon_queries.len(), &values_per_root[t])?;
                    canon_values_per_root.push(cv);
                    root_digests.push(roots[t].root);
                    whir_comms.push(whir::Commitment { root: roots[t].root });
                }
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let w = self.width;
                let q_count = canon_queries.len();

                if lifted.row_evals.len() != num_tables {
                    return Err(Error("unexpected LiftWHIR multi-root row_evals table count"));
                }
                let mut canon_row_evals = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    if lifted.row_evals[t].len() != q_count {
                        return Err(Error("unexpected LiftWHIR multi-root row_evals query count"));
                    }
                    let mut per_q = Vec::with_capacity(q_count);
                    for q_idx in 0..q_count {
                        let raw_flat = &lifted.row_evals[t][q_idx];
                        if raw_flat.len() != num_rows * w {
                            return Err(Error("unexpected LiftWHIR multi-root row_evals shape"));
                        }
                        let flat: Vec<F> = raw_flat.iter().map(|x| x.canonicalized()).collect();
                        let got = PackedTable::evaluate_slice(
                            lift_vars,
                            w,
                            &flat,
                            &canon_queries[q_idx][row_logical_vars..],
                        )
                        .map_err(|_| Error("lift multi-root top evaluation"))?;
                        let got_canon: Vec<F> = got.into_iter().map(|x| x.canonicalized()).collect();
                        if got_canon != canon_values_per_root[t][q_idx] {
                            return Err(Error(
                                "LiftWHIR multi-root top-level matrix evaluation check failed",
                            ));
                        }
                        per_q.push(flat);
                    }
                    canon_row_evals.push(per_q);
                }

                let mut child = self.begin_multi_transcript::<H>(
                    parent,
                    &root_digests,
                    &canon_queries,
                    &canon_values_per_root,
                    context,
                );
                child.append_message(b"LiftWHIR multi-root row evals v1", &canon_row_evals);
                let gamma: E = child.get_challenge(b"WHIR batch gamma v1");

                let mut row_eval_claims: Vec<Vec<E>> = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let mut claims = vec![E::zero(); num_rows];
                    let mut gamma_pow = E::one();
                    for flat in &canon_row_evals[t] {
                        for l in 0..w {
                            for r in 0..num_rows {
                                claims[r] += gamma_pow * flat[r * w + l];
                            }
                            gamma_pow *= gamma;
                        }
                    }
                    row_eval_claims.push(claims);
                }

                let low_q_refs: Vec<&[MatrixPair<F>]> =
                    canon_queries.iter().map(|q| &q[..row_logical_vars]).collect();
                whir::lift_verify_multi_root::<F, E, H, _>(
                    lp,
                    &mut child,
                    &whir_comms,
                    &row_eval_claims,
                    &lifted.lift_proof,
                    |all_alphas| {
                        self.eval_batched_weights_on_final_cube_for(
                            row_logical_vars,
                            lp.inner.num_vars,
                            lp.inner.final_vars,
                            &low_q_refs,
                            gamma,
                            all_alphas,
                        )
                    },
                )
            }
            _ => Err(Error("WHIR / LiftWHIR multi-root proof variant mismatch")),
        }
    }

    fn begin_deferred_transcript<H: Hash>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[H::Output],
        stage_table_indices: &[&[usize]],
        stage_queries: &[Vec<Vec<MatrixPair<F>>>],
        stage_values: &[Vec<Vec<Vec<F>>>],
        context: H::Output,
    ) -> Transcript<E> {
        parent.append_message(
            b"HasteBoots deferred multi-stage WHIR claims v1",
            &(context, roots, stage_table_indices, stage_queries, stage_values),
        );
        if parent.is_classical() {
            return parent
                .fork_classical_extension::<F, E>(
                    b"classical deferred multi-stage WHIR child v1",
                    b"deferred multi-stage WHIR PCS",
                )
                .expect("classical deferred WHIR parent");
        }
        let mut seed = [0u8; 32];
        parent.get_challenge_bytes(b"deferred multi-stage WHIR child seed v1", &mut seed);
        let mut child = Transcript::new_direct_extension::<F>();
        child.append_message(
            b"deferred multi-stage WHIR child v1",
            &(
                context,
                roots,
                stage_table_indices,
                stage_queries,
                stage_values,
                seed,
            ),
        );
        child
    }

    /// Authenticate `S` deferred query stages across `U` deduplicated commitments in ONE
    /// single WHIR / LiftWHIR multi-root proof via Schwartz-Zippel stage folding `beta`.
    pub fn open_deferred_multi_root<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&State<F, E, H>],
        stages: &[DeferredStageClaim<F>],
    ) -> Result<MultiRootProof<F, E, H::Output>, Error> {
        self.open_deferred_multi_root_inner::<H>(parent, roots, states, stages, None)
    }

    /// Authenticate `S` deferred query stages with explicit per-table public `LiftRowLayout` templates.
    pub fn open_deferred_multi_root_with_layouts<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&State<F, E, H>],
        stages: &[DeferredStageClaim<F>],
        layouts: &[whir::LiftRowLayout],
    ) -> Result<MultiRootProof<F, E, H::Output>, Error> {
        self.open_deferred_multi_root_inner::<H>(parent, roots, states, stages, Some(layouts))
    }

    fn open_deferred_multi_root_inner<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&State<F, E, H>],
        stages: &[DeferredStageClaim<F>],
        layouts_opt: Option<&[whir::LiftRowLayout]>,
    ) -> Result<MultiRootProof<F, E, H::Output>, Error> {
        use rayon::prelude::*;
        let num_tables = roots.len();
        let num_stages = stages.len();
        if num_tables == 0 || states.len() != num_tables || num_stages == 0 {
            return Err(Error("deferred multi-root empty or table count mismatch"));
        }
        let context = self.context_digest::<H>();
        let mut root_digests = Vec::with_capacity(num_tables);
        for t in 0..num_tables {
            if states[t].context != context {
                return Err(Error("deferred source context mismatch"));
            }
            root_digests.push(roots[t].root);
        }

        // Validate distinct stage table indices and canonicalize all stage queries/values.
        let mut queried_pos: Vec<Vec<Option<usize>>> = vec![vec![None; num_stages]; num_tables];
        let canon_stage_queries = self.canonical_stage_queries(stages)?;
        let mut canon_stage_values: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
        let mut stage_idx_refs: Vec<&[usize]> = Vec::with_capacity(num_stages);

        for (s, stage) in stages.iter().enumerate() {
            if stage.table_indices.is_empty()
                || stage.queries.is_empty()
                || stage.values_per_table.len() != stage.table_indices.len()
            {
                return Err(Error("deferred stage shape mismatch"));
            }
            let mut cv_stage = Vec::with_capacity(stage.table_indices.len());
            for (pos, &u) in stage.table_indices.iter().enumerate() {
                if u >= num_tables || queried_pos[u][s].is_some() {
                    return Err(Error("deferred stage invalid or duplicate table index"));
                }
                queried_pos[u][s] = Some(pos);
                cv_stage.push(self.canonical_values(
                    canon_stage_queries[s].len(),
                    &stage.values_per_table[pos],
                )?);
            }
            canon_stage_values.push(cv_stage);
            stage_idx_refs.push(&stage.table_indices);
        }

        let w = self.width;
        match &self.inner {
            InnerParams::Plain(p) => {
                let mut plain_states = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let InnerState::Plain(st) = &states[t].inner else {
                        return Err(Error("WHIR / LiftWHIR parameter-state mismatch"));
                    };
                    if st.bound_root != roots[t].root {
                        return Err(Error("deferred plain root mismatch"));
                    }
                    plain_states.push(st);
                }
                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_stage_values,
                    context,
                );
                if stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");

                let total_len = 1usize << p.num_vars;
                let stage_weights: Vec<Vec<E>> = (0..num_stages)
                    .into_par_iter()
                    .map(|s| -> Result<Vec<E>, Error> {
                        let q_refs: Vec<&[MatrixPair<F>]> =
                            canon_stage_queries[s].iter().map(Vec::as_slice).collect();
                        let zero_vals = vec![vec![F::zero(); w]; canon_stage_queries[s].len()];
                        let mut ws = self
                            .build_batched_weights_for(
                                self.logical_vars,
                                p.num_vars,
                                &q_refs,
                                &zero_vals,
                                gamma,
                            )
                            .0;
                        if let Some(poly_size) = stages[s].ntt_poly_size {
                            apply_ntt_transpose_to_weights::<F, E>(poly_size, &mut ws)?;
                        }
                        Ok(ws)
                    })
                    .collect::<Result<Vec<_>, _>>()?;

                if self.batchfold.is_some() && !self.zk_blinding {
                    let proof = batchfold::prove_plain::<F, E, H>(
                        p,
                        &mut child,
                        &plain_states,
                        stages,
                        &canon_stage_values,
                        stage_weights,
                        gamma,
                    )?;
                    if parent.is_classical() {
                        parent
                            .finish_classical_child(&mut child)
                            .map_err(|_| Error("classical PlainBatchFold child finish"))?;
                    }
                    return Ok(MultiRootProof::PlainBatchFold(proof));
                }

                // Build `c[u][s]` and collect `cross_evals` for unqueried `(u, s)`.
                let mut claimed_cs: Vec<Vec<Option<E>>> = vec![vec![None; num_stages]; num_tables];
                for s in 0..num_stages {
                    for (pos, &u) in stages[s].table_indices.iter().enumerate() {
                        let mut claim = E::zero();
                        let mut gp = E::one();
                        for value in &canon_stage_values[s][pos] {
                            for &v in value {
                                claim += gp * E::from_base(v);
                                gp *= gamma;
                            }
                        }
                        claimed_cs[u][s] = Some(claim);
                    }
                }
                let per_table_cs: Vec<Vec<E>> = (0..num_tables)
                    .into_par_iter()
                    .map(|u| {
                        let evals = &plain_states[u].evals;
                        let mut out = vec![E::zero(); num_stages];
                        for s in 0..num_stages {
                            if let Some(c) = claimed_cs[u][s] {
                                out[s] = c;
                            } else {
                                let ws = &stage_weights[s];
                                let mut acc = E::zero();
                                for (&mv, &wv) in evals.iter().zip(ws.iter()) {
                                    acc += wv * mv;
                                }
                                out[s] = acc;
                            }
                        }
                        out
                    })
                    .collect();
                let mut cross_evals = Vec::new();
                for u in 0..num_tables {
                    for s in 0..num_stages {
                        if queried_pos[u][s].is_none() {
                            cross_evals.push(per_table_cs[u][s]);
                        }
                    }
                }
                child.append_message(b"WHIR deferred cross evals v1", &cross_evals);
                let beta: E = child.get_challenge(b"WHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }
                let mut combined_weights = vec![E::zero(); total_len];
                combined_weights
                    .par_chunks_mut(1024)
                    .enumerate()
                    .for_each(|(c_idx, dst)| {
                        let start = c_idx * 1024;
                        let chunk_len = dst.len();
                        for (s, ws) in stage_weights.iter().enumerate() {
                            let b = beta_pows[s];
                            for (d, &wv) in dst.iter_mut().zip(&ws[start..start + chunk_len]) {
                                *d += b * wv;
                            }
                        }
                    });
                let combined_claims: Vec<E> = (0..num_tables)
                    .map(|u| {
                        let mut acc = E::zero();
                        for s in 0..num_stages {
                            acc += beta_pows[s] * per_table_cs[u][s];
                        }
                        acc
                    })
                    .collect();
                let shared_proof = if self.zk_blinding {
                    let mut rng = rand::rng();
                    whir::prove_shared_multi_root_zk::<F, E, H, _>(
                        p,
                        &mut child,
                        &plain_states,
                        combined_weights,
                        &combined_claims,
                        &mut rng,
                    )?
                } else {
                    whir::prove_shared_multi_root::<F, E, H>(
                        p,
                        &mut child,
                        &plain_states,
                        combined_weights,
                        &combined_claims,
                    )?
                };
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred WHIR child finish"))?;
                }
                Ok(MultiRootProof::DeferredPlain(DeferredPlainMultiMatrixProof {
                    cross_evals,
                    shared_proof,
                }))
            }
            InnerParams::Lifted(lp) => {
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let row_cells = 1usize << row_logical_vars;
                let row_len = 1usize << lp.inner.num_vars;
                let eff_layouts = deferred_lift_layouts(
                    layouts_opt,
                    num_tables,
                    num_rows,
                    &canon_stage_queries,
                    w,
                )?;
                let first_logical_rows: Vec<Vec<usize>> =
                    eff_layouts.iter().map(first_lift_rows).collect();

                let mut lift_states = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let InnerState::Lifted(st) = &states[t].inner else {
                        return Err(Error("WHIR / LiftWHIR parameter-state mismatch"));
                    };
                    if st.bound_root != roots[t].root {
                        return Err(Error("deferred LiftWHIR root mismatch"));
                    }
                    if st.phys_rows != eff_layouts[t].phys_rows {
                        return Err(Error("LiftWHIR state physical row count mismatch"));
                    }
                    lift_states.push(st);
                }

                // Evaluate per-stage physical row evaluations `row_evals[s][pos][q_idx]` (len `phys_rows * w`).
                let mut row_evals: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
                for s in 0..num_stages {
                    let q_count = canon_stage_queries[s].len();
                    let t_indices = &stages[s].table_indices;
                    let s_tables = t_indices.len();
                    let low_q_refs: Vec<&[MatrixPair<F>]> = canon_stage_queries[s]
                        .iter()
                        .map(|q| &q[..row_logical_vars])
                        .collect();
                    let mut common_low = if q_count > 1 { row_logical_vars } else { 0 };
                    for q in low_q_refs.iter().skip(1) {
                        common_low = common_low.min(
                            low_q_refs[0]
                                .iter()
                                .zip(q.iter())
                                .take_while(|(a, b)| a == b)
                                .count(),
                        );
                    }
                    let mut stage_phys_offsets = Vec::with_capacity(s_tables);
                    let mut stage_phys_tasks: Vec<(usize, usize, usize)> = Vec::new();
                    for (pos, &u) in t_indices.iter().enumerate() {
                        stage_phys_offsets.push(stage_phys_tasks.len());
                        for pr in 0..eff_layouts[u].phys_rows {
                            stage_phys_tasks.push((pos, u, pr));
                        }
                    }
                    let stage_ntt_poly = stages[s].ntt_poly_size;
                    if let Some(poly_size) = stage_ntt_poly {
                        if !poly_size.is_power_of_two()
                            || poly_size < w
                            || (row_cells * w) % poly_size != 0
                        {
                            return Err(Error("invalid LiftWHIR Virtual-NTT polynomial size"));
                        }
                        F::init_ntt_table(poly_size.ilog2())
                            .map_err(|_| Error("Virtual-NTT table init failed"))?;
                    }
                    let padded_lanes = 1usize << self.lane_vars;
                    let row_eval_len = 1usize << lp.inner.num_vars;
                    let all_per_task: Vec<Vec<Vec<F>>> = if use_block_dots(
                        w, q_count, row_logical_vars, stage_ntt_poly,
                    ) {
                        block_stage_rows(&lift_states, &stage_phys_tasks, row_eval_len,
                            low_q_refs[0], stage_ntt_poly)?
                    } else if let Some(poly_size) = stage_ntt_poly {
                        if padded_lanes == w {
                            // Adjoint Virtual-NTT: compute `NTT^T(W_{q, l})` ONCE per query lane
                            // (~4–8 inverse NTT passes) instead of running `~16,896` forward NTTs
                            // over every physical row! Also reads `lift_states[u].evals` directly.
                            let mut q_lane_weights: Vec<Vec<Vec<F>>> = Vec::with_capacity(q_count);
                            for q in &low_q_refs {
                                let mut lw = build_base_query_lane_weights(row_logical_vars, w, q);
                                for lane_w in &mut lw {
                                    apply_ntt_transpose_to_base_weights(poly_size, lane_w)?;
                                }
                                q_lane_weights.push(lw);
                            }
                            let u8_lut = whir::make_u8_lut::<F>();
                            stage_phys_tasks
                                .par_iter()
                                .map(|&(_pos, u, pr)| {
                                    let mut per_q = Vec::with_capacity(q_count);
                                    for lw in &q_lane_weights {
                                        let mut vals = Vec::with_capacity(w);
                                        for w_vec in lw {
                                            vals.push(lift_states[u].dot_base_f_row(
                                                pr,
                                                row_eval_len,
                                                w_vec,
                                                &u8_lut,
                                            ));
                                        }
                                        per_q.push(vals);
                                    }
                                    Ok(per_q)
                                })
                                .collect::<Result<Vec<_>, Error>>()?
                        } else {
                            let log_poly = poly_size.ilog2();
                            stage_phys_tasks
                                .par_iter()
                                .map(|&(_pos, u, pr)| {
                                    let mut row_buf = lift_source_row(
                                        states[u].table.values(),
                                        &first_logical_rows[u],
                                        pr,
                                        row_cells,
                                        w,
                                    )
                                    .to_vec();
                                    let native = F::get_ntt_table(log_poly)
                                        .map_err(|_| Error("Virtual-NTT table missing"))?;
                                    for poly in row_buf.chunks_exact_mut(poly_size) {
                                        native.transform_slice(poly);
                                    }
                                    if q_count > 1 && common_low > 0 {
                                        PackedTable::evaluate_many_slices(
                                            row_logical_vars,
                                            w,
                                            &row_buf,
                                            &low_q_refs,
                                        )
                                        .map_err(|_| Error("deferred lift virtual-NTT row evaluation"))
                                    } else {
                                        low_q_refs
                                            .iter()
                                            .map(|q| {
                                                PackedTable::evaluate_slice(
                                                    row_logical_vars,
                                                    w,
                                                    &row_buf,
                                                    q,
                                                )
                                                .map_err(|_| {
                                                    Error("deferred lift virtual-NTT row evaluation")
                                                })
                                            })
                                            .collect()
                                    }
                                })
                                .collect::<Result<Vec<_>, _>>()?
                        }
                    } else if q_count > 1 && common_low > 0 {
                        let u8_lut = whir::make_u8_lut::<F>();
                        stage_phys_tasks
                            .par_iter()
                            .map(|&(_pos, u, pr)| {
                                let row_cow = if padded_lanes == w {
                                    lift_states[u].row_as_cow(pr, row_eval_len, &u8_lut)
                                } else {
                                    std::borrow::Cow::Borrowed(lift_source_row(
                                        states[u].table.values(),
                                        &first_logical_rows[u],
                                        pr,
                                        row_cells,
                                        w,
                                    ))
                                };
                                PackedTable::evaluate_many_slices(
                                    row_logical_vars,
                                    w,
                                    &row_cow,
                                    &low_q_refs,
                                )
                                .map_err(|_| Error("deferred lift row evaluation"))
                            })
                            .collect::<Result<Vec<_>, _>>()?
                    } else {
                        let u8_lut = whir::make_u8_lut::<F>();
                        let total_tq = stage_phys_tasks.len() * q_count;
                        let flat_q: Vec<Vec<F>> = (0..total_tq)
                            .into_par_iter()
                            .map(|idx| {
                                let t_idx = idx / q_count;
                                let q_idx = idx % q_count;
                                let (_pos, u, pr) = stage_phys_tasks[t_idx];
                                let row_cow = if padded_lanes == w {
                                    lift_states[u].row_as_cow(pr, row_eval_len, &u8_lut)
                                } else {
                                    std::borrow::Cow::Borrowed(lift_source_row(
                                        states[u].table.values(),
                                        &first_logical_rows[u],
                                        pr,
                                        row_cells,
                                        w,
                                    ))
                                };
                                PackedTable::evaluate_slice(
                                    row_logical_vars,
                                    w,
                                    &row_cow,
                                    low_q_refs[q_idx],
                                )
                                .map_err(|_| Error("deferred lift row evaluation"))
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        flat_q.chunks_exact(q_count).map(|c| c.to_vec()).collect()
                    };
                    let mut stage_rows = Vec::with_capacity(s_tables);
                    for pos in 0..s_tables {
                        let u = t_indices[pos];
                        let pr_count = eff_layouts[u].phys_rows;
                        let task_base = stage_phys_offsets[pos];
                        let mut per_q = Vec::with_capacity(q_count);
                        for q_idx in 0..q_count {
                            let mut phys_flat = Vec::with_capacity(pr_count * w);
                            for pr in 0..pr_count {
                                phys_flat.extend(
                                    all_per_task[task_base + pr][q_idx]
                                        .iter()
                                        .map(|x| x.canonicalized()),
                                );
                            }
                            let full_flat = eff_layouts[u].expand_row_evals(&phys_flat, w)?;
                            let got = PackedTable::evaluate_slice(
                                lift_vars,
                                w,
                                &full_flat,
                                &canon_stage_queries[s][q_idx][row_logical_vars..],
                            )
                            .map_err(|_| Error("deferred lift top evaluation"))?;
                            let got_canon: Vec<F> =
                                got.into_iter().map(|x| x.canonicalized()).collect();
                            if got_canon != canon_stage_values[s][pos][q_idx] {
                                return Err(Error("false deferred ordered source claim"));
                            }
                            per_q.push(phys_flat);
                        }
                        stage_rows.push(per_q);
                    }
                    row_evals.push(stage_rows);
                }

                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_stage_values,
                    context,
                );
                if layouts_opt.is_some() {
                    child.append_message(b"LiftWHIR deferred row layouts v1", &eff_layouts);
                }
                if stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                child.append_message(b"LiftWHIR deferred row evals v1", &row_evals);
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");

                // Build compressed low-variable weights for each stage (folding NTT^T when virtual).
                let stage_weights: Vec<Vec<E>> = (0..num_stages)
                    .into_par_iter()
                    .map(|s| -> Result<Vec<E>, Error> {
                        let low_q_refs: Vec<&[MatrixPair<F>]> = canon_stage_queries[s]
                            .iter()
                            .map(|q| &q[..row_logical_vars])
                            .collect();
                        let zero_vals = vec![vec![F::zero(); w]; canon_stage_queries[s].len()];
                        let mut ws = self
                            .build_batched_weights_for(
                                row_logical_vars,
                                lp.inner.num_vars,
                                &low_q_refs,
                                &zero_vals,
                                gamma,
                            )
                            .0;
                        if let Some(poly_size) = stages[s].ntt_poly_size {
                            apply_ntt_transpose_to_weights::<F, E>(poly_size, &mut ws)?;
                        }
                        Ok(ws)
                    })
                    .collect::<Result<Vec<_>, _>>()?;

                if self.batchfold.is_some() {
                    if self.zk_blinding {
                        let mut rng = rand::rng();
                        let proof = batchfold::prove_zk::<F, E, H, _>(
                            lp, &mut child, &lift_states, stages, &eff_layouts, row_evals,
                            stage_weights, w, gamma, &mut rng,
                        )?;
                        if parent.is_classical() {
                            parent.finish_classical_child(&mut child)
                                .map_err(|_| Error("classical ZkBatchFold child finish"))?;
                        }
                        return Ok(MultiRootProof::ZkBatchFold(proof));
                    }
                    let proof = batchfold::prove::<F, E, H>(
                        lp, &mut child, &lift_states, stages, &eff_layouts, row_evals,
                        stage_weights, w, gamma,
                    )?;
                    if parent.is_classical() {
                        parent.finish_classical_child(&mut child)
                            .map_err(|_| Error("classical BatchFold child finish"))?;
                    }
                    return Ok(MultiRootProof::BatchFold(proof));
                }

                // Known stage physical row claims for queried `(u, s)`.
                let mut known_claims: Vec<Vec<Option<Vec<E>>>> =
                    vec![vec![None; num_stages]; num_tables];
                for s in 0..num_stages {
                    for (pos, &u) in stages[s].table_indices.iter().enumerate() {
                        let pr_count = eff_layouts[u].phys_rows;
                        let mut claims = vec![E::zero(); pr_count];
                        let mut gp = E::one();
                        for phys_flat in &row_evals[s][pos] {
                            for l in 0..w {
                                for r in 0..pr_count {
                                    claims[r] += gp * phys_flat[r * w + l];
                                }
                                gp *= gamma;
                            }
                        }
                        known_claims[u][s] = Some(claims);
                    }
                }

                let cross_evals =
                    missing_stage_evaluations(&lift_states, &queried_pos, &stage_weights, row_len);
                child.append_message(b"LiftWHIR deferred cross evals v1", &cross_evals);
                let beta: E = child.get_challenge(b"LiftWHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }

                let mut combined_weights = vec![E::zero(); row_len];
                combined_weights
                    .par_chunks_mut(1024)
                    .enumerate()
                    .for_each(|(c_idx, dst)| {
                        let start = c_idx * 1024;
                        let chunk_len = dst.len();
                        for (s, ws) in stage_weights.iter().enumerate() {
                            let b = beta_pows[s];
                            for (d, &wv) in dst.iter_mut().zip(&ws[start..start + chunk_len]) {
                                *d += b * wv;
                            }
                        }
                    });
                let mut missing = cross_evals.iter();
                let combined_claims: Vec<Vec<E>> = (0..num_tables)
                    .map(|u| {
                        let pr_count = eff_layouts[u].phys_rows;
                        let mut rows = vec![E::zero(); pr_count];
                        for s in 0..num_stages {
                            let b = beta_pows[s];
                            let values = known_claims[u][s].as_ref().unwrap_or_else(|| {
                                missing.next().expect("one result per missing stage")
                            });
                            for r in 0..pr_count {
                                rows[r] += b * values[r];
                            }
                        }
                        rows
                    })
                    .collect();

                let lift_proof = whir::lift_prove_multi_root::<F, E, H>(
                    lp,
                    &mut child,
                    &lift_states,
                    combined_weights,
                    &combined_claims,
                )?;
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred LiftWHIR child finish"))?;
                }
                Ok(MultiRootProof::DeferredLifted(DeferredLiftMultiMatrixProof {
                    row_evals,
                    cross_evals,
                    lift_proof,
                }))
            }
        }
    }

    /// Verify `S` deferred query stages across `U` deduplicated commitments in ONE
    /// single WHIR / LiftWHIR multi-root proof.
    pub fn verify_deferred_multi_root<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        stages: &[DeferredStageClaim<F>],
        proof: &MultiRootProof<F, E, H::Output>,
    ) -> Result<(), Error> {
        self.verify_deferred_multi_root_inner::<H>(parent, roots, stages, None, proof)
    }

    /// Verify `S` deferred query stages with explicit per-table public `LiftRowLayout` templates.
    pub fn verify_deferred_multi_root_with_layouts<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        stages: &[DeferredStageClaim<F>],
        layouts: &[whir::LiftRowLayout],
        proof: &MultiRootProof<F, E, H::Output>,
    ) -> Result<(), Error> {
        self.verify_deferred_multi_root_inner::<H>(parent, roots, stages, Some(layouts), proof)
    }

    fn verify_deferred_multi_root_inner<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        stages: &[DeferredStageClaim<F>],
        layouts_opt: Option<&[whir::LiftRowLayout]>,
        proof: &MultiRootProof<F, E, H::Output>,
    ) -> Result<(), Error> {
        let num_tables = roots.len();
        let num_stages = stages.len();
        if num_tables == 0 || num_stages == 0 {
            return Err(Error("deferred multi-root empty input"));
        }
        let context = self.context_digest::<H>();
        let root_digests: Vec<H::Output> = roots.iter().map(|r| r.root).collect();
        let whir_comms: Vec<whir::Commitment<H::Output>> = roots
            .iter()
            .map(|r| whir::Commitment { root: r.root })
            .collect();

        let canon_stage_queries = self.canonical_stage_queries(stages)?;
        let queried_pos = map_queries(stages, |stage| {
            stage_positions(&stage.table_indices, num_tables)
                .ok_or(Error("deferred stage invalid or duplicate table index"))
        })?;
        let mut canon_stage_values: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
        let mut stage_idx_refs: Vec<&[usize]> = Vec::with_capacity(num_stages);

        for (s, stage) in stages.iter().enumerate() {
            if stage.table_indices.is_empty()
                || stage.queries.is_empty()
                || stage.values_per_table.len() != stage.table_indices.len()
            {
                return Err(Error("deferred stage shape mismatch"));
            }
            let mut cv_stage = Vec::with_capacity(stage.table_indices.len());
            for pos in 0..stage.table_indices.len() {
                cv_stage.push(self.canonical_values(
                    canon_stage_queries[s].len(),
                    &stage.values_per_table[pos],
                )?);
            }
            canon_stage_values.push(cv_stage);
            stage_idx_refs.push(&stage.table_indices);
        }

        let w = self.width;
        match (&self.inner, proof) {
            (InnerParams::Plain(p), MultiRootProof::PlainBatchFold(pb)) => {
                if self.batchfold.is_none() || self.zk_blinding {
                    return Err(Error("deferred plain BatchFold profile mismatch"));
                }
                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_stage_values,
                    context,
                );
                if stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");
                batchfold::verify_plain::<F, E, H>(
                    self,
                    p,
                    &mut child,
                    &whir_comms,
                    stages,
                    &canon_stage_values,
                    &canon_stage_queries,
                    gamma,
                    pb,
                )?;
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical PlainBatchFold child finish"))?;
                }
                Ok(())
            }
            (InnerParams::Plain(p), MultiRootProof::DeferredPlain(dp)) => {
                if self.batchfold.is_some() && !self.zk_blinding {
                    return Err(Error("deferred plain WHIR expected PlainBatchFold"));
                }
                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_stage_values,
                    context,
                );
                if stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");

                let mut expected_missing = 0usize;
                for u in 0..num_tables {
                    for s in 0..num_stages {
                        if queried_pos[s][u].is_none() {
                            expected_missing += 1;
                        }
                    }
                }
                if dp.cross_evals.len() != expected_missing {
                    return Err(Error("deferred plain cross_evals length mismatch"));
                }
                child.append_message(b"WHIR deferred cross evals v1", &dp.cross_evals);
                let beta: E = child.get_challenge(b"WHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }

                let mut cross_cursor = 0usize;
                let mut combined_claims = Vec::with_capacity(num_tables);
                for u in 0..num_tables {
                    let mut acc = E::zero();
                    for s in 0..num_stages {
                        let c_us = if let Some(pos) = queried_pos[s][u] {
                            let mut claim = E::zero();
                            let mut gp = E::one();
                            for value in &canon_stage_values[s][pos] {
                                for &v in value {
                                    claim += gp * E::from_base(v);
                                    gp *= gamma;
                                }
                            }
                            claim
                        } else {
                            let v = dp.cross_evals[cross_cursor];
                            cross_cursor += 1;
                            v
                        };
                        acc += beta_pows[s] * c_us;
                    }
                    combined_claims.push(acc);
                }

                let eval_cube = |all_alphas: &[E]| {
                    let cube_len = 1usize << p.final_vars;
                    let mut acc = vec![E::zero(); cube_len];
                    for s in 0..num_stages {
                        let q_refs: Vec<&[MatrixPair<F>]> =
                            canon_stage_queries[s].iter().map(Vec::as_slice).collect();
                        let stage_cube = self.eval_batched_weights_on_final_cube_with_ntt(
                            self.logical_vars,
                            p.num_vars,
                            p.final_vars,
                            &q_refs,
                            gamma,
                            all_alphas,
                            stages[s].ntt_poly_size,
                        )?;
                        let b = beta_pows[s];
                        for (dst, src) in acc.iter_mut().zip(stage_cube) {
                            *dst += b * src;
                        }
                    }
                    Ok(acc)
                };
                if self.zk_blinding {
                    whir::verify_shared_multi_root_zk::<F, E, H, _>(
                        p,
                        &mut child,
                        &whir_comms,
                        &combined_claims,
                        &dp.shared_proof,
                        eval_cube,
                    )?;
                } else {
                    whir::verify_shared_multi_root::<F, E, H, _>(
                        p,
                        &mut child,
                        &whir_comms,
                        &combined_claims,
                        &dp.shared_proof,
                        eval_cube,
                    )?;
                }
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred WHIR child finish"))?;
                }
                Ok(())
            }
            (InnerParams::Lifted(lp), _) => {
                let rows = match (self.batchfold, proof) {
                    (None, MultiRootProof::DeferredLifted(dl)) => &dl.row_evals,
                    (Some(()), MultiRootProof::BatchFold(b)) if !self.zk_blinding => &b.row_evals,
                    (Some(()), MultiRootProof::ZkBatchFold(b)) if self.zk_blinding => &b.row_evals,
                    _ => return Err(Error("deferred LiftWHIR profile mismatch")),
                };
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let eff_layouts = deferred_lift_layouts(
                    layouts_opt,
                    num_tables,
                    num_rows,
                    &canon_stage_queries,
                    w,
                )?;

                if rows.len() != num_stages {
                    return Err(Error("deferred lift row_evals stage count mismatch"));
                }
                let mut canon_row_evals: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
                for s in 0..num_stages {
                    let s_tables = stages[s].table_indices.len();
                    let q_count = canon_stage_queries[s].len();
                    if rows[s].len() != s_tables {
                        return Err(Error("deferred lift row_evals table count mismatch"));
                    }
                    let mut stage_rows = Vec::with_capacity(s_tables);
                    for pos in 0..s_tables {
                        let u = stages[s].table_indices[pos];
                        let pr_count = eff_layouts[u].phys_rows;
                        if rows[s][pos].len() != q_count {
                            return Err(Error("deferred lift row_evals query count mismatch"));
                        }
                        let mut per_q = Vec::with_capacity(q_count);
                        for q_idx in 0..q_count {
                            let raw_flat = &rows[s][pos][q_idx];
                            if raw_flat.len() != pr_count * w {
                                return Err(Error("deferred lift row_evals shape mismatch"));
                            }
                            let phys_flat: Vec<F> =
                                raw_flat.iter().map(|x| x.canonicalized()).collect();
                            let full_flat = eff_layouts[u].expand_row_evals(&phys_flat, w)?;
                            let got = PackedTable::evaluate_slice(
                                lift_vars,
                                w,
                                &full_flat,
                                &canon_stage_queries[s][q_idx][row_logical_vars..],
                            )
                            .map_err(|_| Error("deferred lift top evaluation"))?;
                            let got_canon: Vec<F> =
                                got.into_iter().map(|x| x.canonicalized()).collect();
                            if got_canon != canon_stage_values[s][pos][q_idx] {
                                return Err(Error(
                                    "deferred LiftWHIR top-level matrix evaluation check failed",
                                ));
                            }
                            per_q.push(phys_flat);
                        }
                        stage_rows.push(per_q);
                    }
                    canon_row_evals.push(stage_rows);
                }

                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_stage_values,
                    context,
                );
                if layouts_opt.is_some() {
                    child.append_message(b"LiftWHIR deferred row layouts v1", &eff_layouts);
                }
                if stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                child.append_message(b"LiftWHIR deferred row evals v1", &canon_row_evals);
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");

                if let MultiRootProof::BatchFold(b) = proof {
                    batchfold::verify::<F, E, H>(
                        self, lp, &mut child, &whir_comms, stages, &eff_layouts,
                        &canon_row_evals, &canon_stage_queries, gamma, b,
                    )?;
                    if parent.is_classical() {
                        parent.finish_classical_child(&mut child)
                            .map_err(|_| Error("classical BatchFold child finish"))?;
                    }
                    return Ok(());
                }
                if let MultiRootProof::ZkBatchFold(b) = proof {
                    batchfold::verify_zk::<F, E, H>(
                        self, lp, &mut child, &whir_comms, stages, &eff_layouts,
                        &canon_row_evals, &canon_stage_queries, gamma, b,
                    )?;
                    if parent.is_classical() {
                        parent.finish_classical_child(&mut child)
                            .map_err(|_| Error("classical ZkBatchFold child finish"))?;
                    }
                    return Ok(());
                }
                let MultiRootProof::DeferredLifted(dl) = proof else {
                    return Err(Error("expected deferred LiftWHIR proof"));
                };
                let mut expected_cross_lens = Vec::new();
                for u in 0..num_tables {
                    for s in 0..num_stages {
                        if queried_pos[s][u].is_none() {
                            expected_cross_lens.push(eff_layouts[u].phys_rows);
                        }
                    }
                }
                if dl.cross_evals.len() != expected_cross_lens.len()
                    || dl
                        .cross_evals
                        .iter()
                        .zip(&expected_cross_lens)
                        .any(|(v, &exp)| v.len() != exp)
                {
                    return Err(Error("deferred lift cross_evals shape mismatch"));
                }
                child.append_message(b"LiftWHIR deferred cross evals v1", &dl.cross_evals);
                let beta: E = child.get_challenge(b"LiftWHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }

                let mut cross_cursor = 0usize;
                let mut combined_claims: Vec<Vec<E>> = Vec::with_capacity(num_tables);
                for u in 0..num_tables {
                    let pr_count = eff_layouts[u].phys_rows;
                    let mut rows = vec![E::zero(); pr_count];
                    for s in 0..num_stages {
                        let b = beta_pows[s];
                        if let Some(pos) = queried_pos[s][u] {
                            let mut gp = E::one();
                            for phys_flat in &canon_row_evals[s][pos] {
                                for l in 0..w {
                                    let scale = b * gp;
                                    for r in 0..pr_count {
                                        rows[r] += scale * phys_flat[r * w + l];
                                    }
                                    gp *= gamma;
                                }
                            }
                        } else {
                            let cv = &dl.cross_evals[cross_cursor];
                            cross_cursor += 1;
                            for r in 0..pr_count {
                                rows[r] += b * cv[r];
                            }
                        }
                    }
                    combined_claims.push(rows);
                }

                whir::lift_verify_multi_root::<F, E, H, _>(
                    lp,
                    &mut child,
                    &whir_comms,
                    &combined_claims,
                    &dl.lift_proof,
                    |all_alphas| {
                        let cube_len = 1usize << lp.inner.final_vars;
                        let mut acc = vec![E::zero(); cube_len];
                        for s in 0..num_stages {
                            let low_q_refs: Vec<&[MatrixPair<F>]> = canon_stage_queries[s]
                                .iter()
                                .map(|q| &q[..row_logical_vars])
                                .collect();
                            let stage_cube = self.eval_batched_weights_on_final_cube_with_ntt(
                                row_logical_vars,
                                lp.inner.num_vars,
                                lp.inner.final_vars,
                                &low_q_refs,
                                gamma,
                                all_alphas,
                                stages[s].ntt_poly_size,
                            )?;
                            let b = beta_pows[s];
                            for (dst, src) in acc.iter_mut().zip(stage_cube) {
                                *dst += b * src;
                            }
                        }
                        Ok(acc)
                    },
                )?;
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred LiftWHIR child finish"))?;
                }
                Ok(())
            }
            _ => Err(Error("WHIR / LiftWHIR deferred multi-root proof variant mismatch")),
        }
    }

    /// OTP-blinded HVZK (`z_IP = 0`) deferred multi-root opening across `U` tables.
    #[allow(clippy::too_many_arguments)]
    pub fn open_deferred_multi_root_blinded_inner<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&State<F, E, H>],
        real_stages: &[DeferredStageClaim<F>],
        masked_stages: &[DeferredStageClaim<F>],
        stage_value_otp_offsets: &[Vec<Vec<usize>>],
        stage_value_otps: &[Vec<Vec<Vec<F>>>],
        layouts_opt: Option<&[whir::LiftRowLayout]>,
        alloc_otp: &mut dyn FnMut(usize) -> Result<(usize, Vec<F>), String>,
    ) -> Result<(MultiRootProof<F, E, H::Output>, Vec<BlindedLinearCheck<F>>), Error> {
        use rayon::prelude::*;
        let num_tables = roots.len();
        let num_stages = real_stages.len();
        if num_tables == 0
            || states.len() != num_tables
            || num_stages == 0
            || masked_stages.len() != num_stages
            || stage_value_otp_offsets.len() != num_stages
            || stage_value_otps.len() != num_stages
        {
            return Err(Error("invalid blinded deferred multi-root input counts"));
        }
        let context = self.context_digest::<H>();
        let mut root_digests = Vec::with_capacity(num_tables);
        for (r, st) in roots.iter().zip(states) {
            if st.context != context {
                return Err(Error("WHIR state parameter context mismatch"));
            }
            root_digests.push(r.root);
        }

        let canon_stage_queries = self.canonical_stage_queries(real_stages)?;
        let mut canon_real_values: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
        let mut canon_masked_values: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
        let mut queried_pos: Vec<Vec<Option<usize>>> = vec![vec![None; num_stages]; num_tables];
        for (s, (rst, mst)) in real_stages.iter().zip(masked_stages).enumerate() {
            if rst.table_indices != mst.table_indices
                || rst.table_indices.is_empty()
                || rst.values_per_table.len() != rst.table_indices.len()
                || mst.values_per_table.len() != rst.table_indices.len()
                || stage_value_otp_offsets[s].len() != rst.table_indices.len()
                || stage_value_otps[s].len() != rst.table_indices.len()
            {
                return Err(Error("invalid blinded deferred stage table count"));
            }
            // The verifier receives the masked stage. Bind it to the same ordered
            // queries and virtual transform that the prover uses for the opening.
            if rst.ntt_poly_size != mst.ntt_poly_size
                || (rst.queries != mst.queries
                    && self.canonical_queries(&mst.queries)? != canon_stage_queries[s])
            {
                return Err(Error("blinded deferred stage query mismatch"));
            }
            let mut r_vals = Vec::with_capacity(rst.table_indices.len());
            let mut m_vals = Vec::with_capacity(mst.table_indices.len());
            for (pos, &u) in rst.table_indices.iter().enumerate() {
                if u >= num_tables || queried_pos[u][s].is_some() {
                    return Err(Error("invalid or duplicate table index in blinded deferred stage"));
                }
                queried_pos[u][s] = Some(pos);
                let count = canon_stage_queries[s].len();
                r_vals.push(self.canonical_values(count, &rst.values_per_table[pos])?);
                m_vals.push(self.canonical_values(count, &mst.values_per_table[pos])?);
            }
            canon_real_values.push(r_vals);
            canon_masked_values.push(m_vals);
        }
        let stage_idx_refs: Vec<&[usize]> = real_stages
            .iter()
            .map(|s| s.table_indices.as_slice())
            .collect();
        let w = self.width;
        let mut checks: Vec<BlindedLinearCheck<F>> = Vec::new();

        match &self.inner {
            InnerParams::Plain(p) => {
                let mut plain_states = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let InnerState::Plain(st) = &states[t].inner else {
                        return Err(Error("WHIR / LiftWHIR parameter-state mismatch"));
                    };
                    if st.bound_root != roots[t].root {
                        return Err(Error("deferred WHIR root mismatch"));
                    }
                    plain_states.push(st);
                }
                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_masked_values,
                    context,
                );
                if real_stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = real_stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");
                let total_len = 1usize << p.num_vars;
                let stage_weights: Vec<Vec<E>> = (0..num_stages)
                    .into_par_iter()
                    .map(|s| -> Result<Vec<E>, Error> {
                        let q_refs: Vec<&[MatrixPair<F>]> =
                            canon_stage_queries[s].iter().map(Vec::as_slice).collect();
                        let zero_vals = vec![vec![F::zero(); w]; canon_stage_queries[s].len()];
                        let mut ws = self
                            .build_batched_weights_for(
                                self.logical_vars,
                                p.num_vars,
                                &q_refs,
                                &zero_vals,
                                gamma,
                            )
                            .0;
                        if let Some(poly_size) = real_stages[s].ntt_poly_size {
                            apply_ntt_transpose_to_weights::<F, E>(poly_size, &mut ws)?;
                        }
                        Ok(ws)
                    })
                    .collect::<Result<Vec<_>, _>>()?;

                let mut real_cs = vec![vec![E::zero(); num_stages]; num_tables];
                let mut masked_cs = vec![vec![E::zero(); num_stages]; num_tables];
                let mut otp_cs = vec![vec![E::zero(); num_stages]; num_tables];
                let mut otp_cs_terms: Vec<Vec<Vec<(usize, E)>>> =
                    vec![vec![Vec::new(); num_stages]; num_tables];
                let mut masked_cross_evals = Vec::new();

                for u in 0..num_tables {
                    let evals = &plain_states[u].evals;
                    for s in 0..num_stages {
                        if let Some(pos) = queried_pos[u][s] {
                            let mut rc = E::zero();
                            let mut mc = E::zero();
                            let mut oc = E::zero();
                            let mut gp = E::one();
                            let mut terms = Vec::new();
                            for (q_idx, r_val) in canon_real_values[s][pos].iter().enumerate() {
                                let m_val = &canon_masked_values[s][pos][q_idx];
                                let o_val = &stage_value_otps[s][pos][q_idx];
                                let o_off = stage_value_otp_offsets[s][pos][q_idx];
                                for l in 0..w {
                                    rc += gp * E::from_base(r_val[l]);
                                    mc += gp * E::from_base(m_val[l]);
                                    oc += gp * E::from_base(o_val[l]);
                                    terms.push((o_off + l, gp));
                                    gp *= gamma;
                                }
                            }
                            real_cs[u][s] = rc;
                            masked_cs[u][s] = mc;
                            otp_cs[u][s] = oc;
                            otp_cs_terms[u][s] = terms;
                        } else {
                            let ws = &stage_weights[s];
                            let mut acc = E::zero();
                            for (&mv, &wv) in evals.iter().zip(ws.iter()) {
                                acc += wv * mv;
                            }
                            let (c_off, c_otp_base) =
                                alloc_otp(E::D).map_err(|_| Error("aux OTP alloc failed"))?;
                            let c_otp = E::from_base_slice(&c_otp_base);
                            let mc = (acc + c_otp).canonicalized();
                            real_cs[u][s] = acc;
                            masked_cs[u][s] = mc;
                            otp_cs[u][s] = c_otp;
                            otp_cs_terms[u][s] =
                                (0..E::D).map(|d| (c_off + d, E::monomial(d))).collect();
                            masked_cross_evals.push(mc);
                        }
                    }
                }
                child.append_message(b"WHIR deferred cross evals v1", &masked_cross_evals);
                let beta: E = child.get_challenge(b"WHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }
                let mut combined_weights = vec![E::zero(); total_len];
                for (s, ws) in stage_weights.iter().enumerate() {
                    let b = beta_pows[s];
                    for (d, &wv) in combined_weights.iter_mut().zip(ws) {
                        *d += b * wv;
                    }
                }
                let mut combined_real = Vec::with_capacity(num_tables);
                let mut combined_masked = Vec::with_capacity(num_tables);
                let mut combined_otps = Vec::with_capacity(num_tables);
                for u in 0..num_tables {
                    let mut cr = E::zero();
                    let mut cm = E::zero();
                    let mut co = E::zero();
                    for s in 0..num_stages {
                        cr += beta_pows[s] * real_cs[u][s];
                        cm += beta_pows[s] * masked_cs[u][s];
                        co += beta_pows[s] * otp_cs[u][s];
                    }
                    combined_real.push(cr);
                    combined_masked.push(cm);
                    combined_otps.push(co);
                }
                let (mask_otp_off, mask_otp_base) =
                    alloc_otp(E::D).map_err(|_| Error("aux mask OTP alloc failed"))?;
                let mask_otp = E::from_base_slice(&mask_otp_base);
                let mut rng = rand::rng();
                let (shared_proof, eta, sigma_otp) =
                    whir::prove_shared_multi_root_zk_blinded::<F, E, H, _>(
                        p,
                        &mut child,
                        &plain_states,
                        combined_weights,
                        &combined_real,
                        &combined_masked,
                        &combined_otps,
                        mask_otp,
                        &mut rng,
                    )?;
                let mut terms: Vec<(usize, Vec<F>)> = Vec::new();
                let mut eta_pow = E::one();
                for u in 0..num_tables {
                    for s in 0..num_stages {
                        let scale = eta_pow * beta_pows[s];
                        for &(idx, c) in &otp_cs_terms[u][s] {
                            terms.push((idx, (scale * c).as_base_slice().to_vec()));
                        }
                    }
                    eta_pow *= eta;
                }
                for d in 0..E::D {
                    terms.push((
                        mask_otp_off + d,
                        (eta_pow * E::monomial(d)).as_base_slice().to_vec(),
                    ));
                }
                checks.push(BlindedLinearCheck {
                    terms,
                    rhs: sigma_otp.as_base_slice().to_vec(),
                });
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred WHIR child finish"))?;
                }
                Ok((
                    MultiRootProof::DeferredPlainBlinded(DeferredPlainBlindedMultiMatrixProof {
                        masked_cross_evals,
                        sigma_otp,
                        shared_proof,
                    }),
                    checks,
                ))
            }
            InnerParams::Lifted(lp) => {
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let row_cells = 1usize << row_logical_vars;
                let row_len = 1usize << lp.inner.num_vars;
                let eff_layouts = deferred_lift_layouts(
                    layouts_opt,
                    num_tables,
                    num_rows,
                    &canon_stage_queries,
                    w,
                )?;
                let first_logical_rows: Vec<Vec<usize>> =
                    eff_layouts.iter().map(first_lift_rows).collect();
                let mut lift_states = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let InnerState::Lifted(st) = &states[t].inner else {
                        return Err(Error("WHIR / LiftWHIR parameter-state mismatch"));
                    };
                    if st.bound_root != roots[t].root {
                        return Err(Error("deferred LiftWHIR root mismatch"));
                    }
                    if st.phys_rows != eff_layouts[t].phys_rows {
                        return Err(Error("LiftWHIR state physical row count mismatch"));
                    }
                    lift_states.push(st);
                }

                let mut real_row_evals: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
                let mut masked_row_evals: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
                let mut row_eval_otps: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
                let mut row_eval_otp_offs: Vec<Vec<Vec<usize>>> = Vec::with_capacity(num_stages);

                for s in 0..num_stages {
                    let q_count = canon_stage_queries[s].len();
                    let t_indices = &real_stages[s].table_indices;
                    let s_tables = t_indices.len();
                    let low_q_refs: Vec<&[MatrixPair<F>]> = canon_stage_queries[s]
                        .iter()
                        .map(|q| &q[..row_logical_vars])
                        .collect();
                    let mut common_low = if q_count > 1 { row_logical_vars } else { 0 };
                    for q in low_q_refs.iter().skip(1) {
                        common_low = common_low.min(
                            low_q_refs[0]
                                .iter()
                                .zip(q.iter())
                                .take_while(|(a, b)| a == b)
                                .count(),
                        );
                    }
                    let mut stage_phys_offsets = Vec::with_capacity(s_tables);
                    let mut stage_phys_tasks: Vec<(usize, usize, usize)> = Vec::new();
                    for (pos, &u) in t_indices.iter().enumerate() {
                        stage_phys_offsets.push(stage_phys_tasks.len());
                        for pr in 0..eff_layouts[u].phys_rows {
                            stage_phys_tasks.push((pos, u, pr));
                        }
                    }
                    let stage_ntt_poly = real_stages[s].ntt_poly_size;
                    if let Some(poly_size) = stage_ntt_poly {
                        if !poly_size.is_power_of_two()
                            || poly_size < w
                            || (row_cells * w) % poly_size != 0
                        {
                            return Err(Error("invalid LiftWHIR Virtual-NTT polynomial size"));
                        }
                        F::init_ntt_table(poly_size.ilog2())
                            .map_err(|_| Error("Virtual-NTT table init failed"))?;
                    }
                    let padded_lanes = 1usize << self.lane_vars;
                    let row_eval_len = 1usize << lp.inner.num_vars;
                    let all_per_task: Vec<Vec<Vec<F>>> = if use_block_dots(
                        w, q_count, row_logical_vars, stage_ntt_poly,
                    ) {
                        block_stage_rows(&lift_states, &stage_phys_tasks, row_eval_len,
                            low_q_refs[0], stage_ntt_poly)?
                    } else if let Some(poly_size) = stage_ntt_poly {
                        if padded_lanes == w {
                            // Adjoint Virtual-NTT: compute `NTT^T(W_{q, l})` ONCE per query lane
                            // (~4–8 inverse NTT passes) instead of running `~16,896` forward NTTs
                            // over every physical row! Also reads `lift_states[u].evals` directly.
                            let mut q_lane_weights: Vec<Vec<Vec<F>>> = Vec::with_capacity(q_count);
                            for q in &low_q_refs {
                                let mut lw = build_base_query_lane_weights(row_logical_vars, w, q);
                                for lane_w in &mut lw {
                                    apply_ntt_transpose_to_base_weights(poly_size, lane_w)?;
                                }
                                q_lane_weights.push(lw);
                            }
                            let u8_lut = whir::make_u8_lut::<F>();
                            stage_phys_tasks
                                .par_iter()
                                .map(|&(_pos, u, pr)| {
                                    let mut per_q = Vec::with_capacity(q_count);
                                    for lw in &q_lane_weights {
                                        let mut vals = Vec::with_capacity(w);
                                        for w_vec in lw {
                                            vals.push(lift_states[u].dot_base_f_row(
                                                pr,
                                                row_eval_len,
                                                w_vec,
                                                &u8_lut,
                                            ));
                                        }
                                        per_q.push(vals);
                                    }
                                    Ok(per_q)
                                })
                                .collect::<Result<Vec<_>, Error>>()?
                        } else {
                            let log_poly = poly_size.ilog2();
                            stage_phys_tasks
                                .par_iter()
                                .map(|&(_pos, u, pr)| {
                                    let mut row_buf = lift_source_row(
                                        states[u].table.values(),
                                        &first_logical_rows[u],
                                        pr,
                                        row_cells,
                                        w,
                                    )
                                    .to_vec();
                                    let native = F::get_ntt_table(log_poly)
                                        .map_err(|_| Error("Virtual-NTT table missing"))?;
                                    for poly in row_buf.chunks_exact_mut(poly_size) {
                                        native.transform_slice(poly);
                                    }
                                    if q_count > 1 && common_low > 0 {
                                        PackedTable::evaluate_many_slices(
                                            row_logical_vars,
                                            w,
                                            &row_buf,
                                            &low_q_refs,
                                        )
                                        .map_err(|_| Error("deferred lift virtual-NTT row evaluation"))
                                    } else {
                                        low_q_refs
                                            .iter()
                                            .map(|q| {
                                                PackedTable::evaluate_slice(
                                                    row_logical_vars,
                                                    w,
                                                    &row_buf,
                                                    q,
                                                )
                                                .map_err(|_| {
                                                    Error("deferred lift virtual-NTT row evaluation")
                                                })
                                            })
                                            .collect()
                                    }
                                })
                                .collect::<Result<Vec<_>, _>>()?
                        }
                    } else if q_count > 1 && common_low > 0 {
                        let u8_lut = whir::make_u8_lut::<F>();
                        stage_phys_tasks
                            .par_iter()
                            .map(|&(_pos, u, pr)| {
                                let row_cow = if padded_lanes == w {
                                    lift_states[u].row_as_cow(pr, row_eval_len, &u8_lut)
                                } else {
                                    std::borrow::Cow::Borrowed(lift_source_row(
                                        states[u].table.values(),
                                        &first_logical_rows[u],
                                        pr,
                                        row_cells,
                                        w,
                                    ))
                                };
                                PackedTable::evaluate_many_slices(
                                    row_logical_vars,
                                    w,
                                    &row_cow,
                                    &low_q_refs,
                                )
                                .map_err(|_| Error("deferred lift row evaluation"))
                            })
                            .collect::<Result<Vec<_>, _>>()?
                    } else {
                        let u8_lut = whir::make_u8_lut::<F>();
                        let total_tq = stage_phys_tasks.len() * q_count;
                        let flat_q: Vec<Vec<F>> = (0..total_tq)
                            .into_par_iter()
                            .map(|idx| {
                                let t_idx = idx / q_count;
                                let q_idx = idx % q_count;
                                let (_pos, u, pr) = stage_phys_tasks[t_idx];
                                let row_cow = if padded_lanes == w {
                                    lift_states[u].row_as_cow(pr, row_eval_len, &u8_lut)
                                } else {
                                    std::borrow::Cow::Borrowed(lift_source_row(
                                        states[u].table.values(),
                                        &first_logical_rows[u],
                                        pr,
                                        row_cells,
                                        w,
                                    ))
                                };
                                PackedTable::evaluate_slice(
                                    row_logical_vars,
                                    w,
                                    &row_cow,
                                    low_q_refs[q_idx],
                                )
                                .map_err(|_| Error("deferred lift row evaluation"))
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        flat_q.chunks_exact(q_count).map(|c| c.to_vec()).collect()
                    };

                    let mut s_real = Vec::with_capacity(s_tables);
                    let mut s_masked = Vec::with_capacity(s_tables);
                    let mut s_otps = Vec::with_capacity(s_tables);
                    let mut s_offs = Vec::with_capacity(s_tables);
                    for pos in 0..s_tables {
                        let u = t_indices[pos];
                        let pr_count = eff_layouts[u].phys_rows;
                        let task_base = stage_phys_offsets[pos];
                        let mut p_real = Vec::with_capacity(q_count);
                        let mut p_masked = Vec::with_capacity(q_count);
                        let mut p_otps = Vec::with_capacity(q_count);
                        let mut p_offs = Vec::with_capacity(q_count);
                        for q_idx in 0..q_count {
                            let mut phys_flat = Vec::with_capacity(pr_count * w);
                            for pr in 0..pr_count {
                                phys_flat.extend(
                                    all_per_task[task_base + pr][q_idx]
                                        .iter()
                                        .map(|x| x.canonicalized()),
                                );
                            }
                            let (r_off, r_otp) = alloc_otp(pr_count * w)
                                .map_err(|_| Error("aux row OTP alloc failed"))?;
                            let phys_masked: Vec<F> = phys_flat
                                .iter()
                                .zip(&r_otp)
                                .map(|(&v, &o)| (v + o).canonicalized())
                                .collect();
                            let top_mats = top_phys_matrices(
                                lift_vars,
                                w,
                                &eff_layouts[u],
                                &canon_stage_queries[s][q_idx][row_logical_vars..],
                            )?;
                            let st_off = stage_value_otp_offsets[s][pos][q_idx];
                            let st_masked = &canon_masked_values[s][pos][q_idx];
                            for out_l in 0..w {
                                let mut rhs_f = -st_masked[out_l];
                                let mut terms = Vec::with_capacity(pr_count * w + 1);
                                terms.push((
                                    st_off + out_l,
                                    E::from_base(-F::one()).as_base_slice().to_vec(),
                                ));
                                for pr in 0..pr_count {
                                    let mat = &top_mats[pr];
                                    for in_l in 0..w {
                                        let m_coeff = mat[out_l * w + in_l];
                                        if !m_coeff.is_zero() {
                                            rhs_f += m_coeff * phys_masked[pr * w + in_l];
                                            terms.push((
                                                r_off + pr * w + in_l,
                                                E::from_base(m_coeff).as_base_slice().to_vec(),
                                            ));
                                        }
                                    }
                                }
                                checks.push(BlindedLinearCheck {
                                    terms,
                                    rhs: E::from_base(rhs_f).as_base_slice().to_vec(),
                                });
                            }
                            p_real.push(phys_flat);
                            p_masked.push(phys_masked);
                            p_otps.push(r_otp);
                            p_offs.push(r_off);
                        }
                        s_real.push(p_real);
                        s_masked.push(p_masked);
                        s_otps.push(p_otps);
                        s_offs.push(p_offs);
                    }
                    real_row_evals.push(s_real);
                    masked_row_evals.push(s_masked);
                    row_eval_otps.push(s_otps);
                    row_eval_otp_offs.push(s_offs);
                }

                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_masked_values,
                    context,
                );
                if layouts_opt.is_some() {
                    child.append_message(b"LiftWHIR deferred row layouts v1", &eff_layouts);
                }
                if real_stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = real_stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                child.append_message(b"LiftWHIR deferred row evals v1", &masked_row_evals);
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");

                let stage_weights: Vec<Vec<E>> = (0..num_stages)
                    .into_par_iter()
                    .map(|s| -> Result<Vec<E>, Error> {
                        let low_q_refs: Vec<&[MatrixPair<F>]> = canon_stage_queries[s]
                            .iter()
                            .map(|q| &q[..row_logical_vars])
                            .collect();
                        let zero_vals = vec![vec![F::zero(); w]; canon_stage_queries[s].len()];
                        let mut ws = self
                            .build_batched_weights_for(
                                row_logical_vars,
                                lp.inner.num_vars,
                                &low_q_refs,
                                &zero_vals,
                                gamma,
                            )
                            .0;
                        if let Some(poly_size) = real_stages[s].ntt_poly_size {
                            apply_ntt_transpose_to_weights::<F, E>(poly_size, &mut ws)?;
                        }
                        Ok(ws)
                    })
                    .collect::<Result<Vec<_>, _>>()?;

                let raw_cross =
                    missing_stage_evaluations(&lift_states, &queried_pos, &stage_weights, row_len);
                let mut real_cs: Vec<Vec<Vec<E>>> = vec![Vec::new(); num_tables];
                let mut masked_cs: Vec<Vec<Vec<E>>> = vec![Vec::new(); num_tables];
                let mut otp_cs: Vec<Vec<Vec<E>>> = vec![Vec::new(); num_tables];
                let mut otp_cs_terms: Vec<Vec<Vec<Vec<(usize, E)>>>> = vec![Vec::new(); num_tables];
                let mut masked_cross_evals: Vec<Vec<E>> = Vec::with_capacity(raw_cross.len());
                let mut cross_idx = 0usize;

                for u in 0..num_tables {
                    let pr_count = eff_layouts[u].phys_rows;
                    real_cs[u] = vec![vec![E::zero(); pr_count]; num_stages];
                    masked_cs[u] = vec![vec![E::zero(); pr_count]; num_stages];
                    otp_cs[u] = vec![vec![E::zero(); pr_count]; num_stages];
                    otp_cs_terms[u] = vec![vec![Vec::new(); pr_count]; num_stages];
                    for s in 0..num_stages {
                        if let Some(pos) = queried_pos[u][s] {
                            let mut gp = E::one();
                            for q_idx in 0..real_row_evals[s][pos].len() {
                                let r_flat = &real_row_evals[s][pos][q_idx];
                                let m_flat = &masked_row_evals[s][pos][q_idx];
                                let o_flat = &row_eval_otps[s][pos][q_idx];
                                let o_off = row_eval_otp_offs[s][pos][q_idx];
                                for l in 0..w {
                                    for r in 0..pr_count {
                                        real_cs[u][s][r] += gp * r_flat[r * w + l];
                                        masked_cs[u][s][r] += gp * m_flat[r * w + l];
                                        otp_cs[u][s][r] += gp * o_flat[r * w + l];
                                        otp_cs_terms[u][s][r].push((o_off + r * w + l, gp));
                                    }
                                    gp *= gamma;
                                }
                            }
                        } else {
                            let rc = &raw_cross[cross_idx];
                            cross_idx += 1;
                            let mut mc_vec = Vec::with_capacity(pr_count);
                            for r in 0..pr_count {
                                let (c_off, c_otp_base) = alloc_otp(E::D)
                                    .map_err(|_| Error("aux cross OTP alloc failed"))?;
                                let c_otp = E::from_base_slice(&c_otp_base);
                                let mc = rc[r] + c_otp;
                                real_cs[u][s][r] = rc[r];
                                masked_cs[u][s][r] = mc;
                                otp_cs[u][s][r] = c_otp;
                                otp_cs_terms[u][s][r] =
                                    (0..E::D).map(|d| (c_off + d, E::monomial(d))).collect();
                                mc_vec.push(mc);
                            }
                            masked_cross_evals.push(mc_vec);
                        }
                    }
                }
                child.append_message(b"LiftWHIR deferred cross evals v1", &masked_cross_evals);
                let beta: E = child.get_challenge(b"LiftWHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }
                let mut combined_weights = vec![E::zero(); row_len];
                combined_weights
                    .par_chunks_mut(1024)
                    .enumerate()
                    .for_each(|(c_idx, dst)| {
                        let start = c_idx * 1024;
                        let chunk_len = dst.len();
                        for (s, ws) in stage_weights.iter().enumerate() {
                            let b = beta_pows[s];
                            for (d, &wv) in dst.iter_mut().zip(&ws[start..start + chunk_len]) {
                                *d += b * wv;
                            }
                        }
                    });
                let mut combined_real = Vec::with_capacity(num_tables);
                let mut combined_masked = Vec::with_capacity(num_tables);
                let mut combined_otps = Vec::with_capacity(num_tables);
                for u in 0..num_tables {
                    let pr_count = eff_layouts[u].phys_rows;
                    let mut cr = vec![E::zero(); pr_count];
                    let mut cm = vec![E::zero(); pr_count];
                    let mut co = vec![E::zero(); pr_count];
                    for s in 0..num_stages {
                        let b = beta_pows[s];
                        for r in 0..pr_count {
                            cr[r] += b * real_cs[u][s][r];
                            cm[r] += b * masked_cs[u][s][r];
                            co[r] += b * otp_cs[u][s][r];
                        }
                    }
                    combined_real.push(cr);
                    combined_masked.push(cm);
                    combined_otps.push(co);
                }

                let (mask_otp_off, mask_otp_base) =
                    alloc_otp(E::D).map_err(|_| Error("aux Lift mask OTP alloc failed"))?;
                let mask_otp = E::from_base_slice(&mask_otp_base);
                let (lift_proof, row_challenges, y_eval_otp) =
                    whir::lift_prove_multi_root_blinded::<F, E, H>(
                        lp,
                        &mut child,
                        &lift_states,
                        combined_weights,
                        &combined_real,
                        &combined_masked,
                        &combined_otps,
                        mask_otp,
                    )?;
                let mut terms: Vec<(usize, Vec<F>)> = Vec::new();
                for d in 0..E::D {
                    terms.push((mask_otp_off + d, E::monomial(d).as_base_slice().to_vec()));
                }
                let mut row_cursor = 0usize;
                for u in 0..num_tables {
                    let pr_count = eff_layouts[u].phys_rows;
                    for r in 0..pr_count {
                        let rc = row_challenges[row_cursor];
                        row_cursor += 1;
                        for s in 0..num_stages {
                            let scale = rc * beta_pows[s];
                            for &(idx, c) in &otp_cs_terms[u][s][r] {
                                terms.push((idx, (scale * c).as_base_slice().to_vec()));
                            }
                        }
                    }
                }
                checks.push(BlindedLinearCheck {
                    terms,
                    rhs: y_eval_otp.as_base_slice().to_vec(),
                });
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred LiftWHIR child finish"))?;
                }
                Ok((
                    MultiRootProof::DeferredLiftedBlinded(DeferredLiftBlindedMultiMatrixProof {
                        masked_row_evals,
                        masked_cross_evals,
                        y_eval_otp,
                        lift_proof,
                    }),
                    checks,
                ))
            }
        }
    }

    /// Verify an OTP-blinded HVZK (`z_IP = 0`) deferred multi-root opening against `masked_stages`,
    /// returning the exact linear OTP checks to enforce against `aux_mask`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_deferred_multi_root_blinded_inner<H: Hash + Send + Sync>(
        &self,
        parent: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        masked_stages: &[DeferredStageClaim<F>],
        stage_value_otp_offsets: &[Vec<Vec<usize>>],
        layouts_opt: Option<&[whir::LiftRowLayout]>,
        proof: &MultiRootProof<F, E, H::Output>,
        mut alloc_otp_offset: &mut dyn FnMut(usize) -> Result<usize, String>,
    ) -> Result<Vec<BlindedLinearCheck<F>>, Error> {
        let num_tables = roots.len();
        let num_stages = masked_stages.len();
        if num_tables == 0 || num_stages == 0 || stage_value_otp_offsets.len() != num_stages {
            return Err(Error(
                "invalid blinded deferred multi-root verifier input counts",
            ));
        }
        let context = self.context_digest::<H>();
        let root_digests: Vec<H::Output> = roots.iter().map(|r| r.root).collect();
        let whir_comms: Vec<whir::Commitment<H::Output>> = roots
            .iter()
            .map(|r| whir::Commitment { root: r.root })
            .collect();

        let canon_stage_queries = self.canonical_stage_queries(masked_stages)?;
        let queried_pos = map_queries(masked_stages, |stage| {
            stage_positions(&stage.table_indices, num_tables).ok_or(Error(
                "invalid or duplicate table index in blinded deferred stage",
            ))
        })?;
        let mut canon_masked_values: Vec<Vec<Vec<Vec<F>>>> = Vec::with_capacity(num_stages);
        for (s, mst) in masked_stages.iter().enumerate() {
            if mst.table_indices.is_empty()
                || mst.values_per_table.len() != mst.table_indices.len()
                || stage_value_otp_offsets[s].len() != mst.table_indices.len()
            {
                return Err(Error("invalid blinded deferred stage table count"));
            }
            let mut m_vals = Vec::with_capacity(mst.table_indices.len());
            for pos in 0..mst.table_indices.len() {
                m_vals.push(
                    self.canonical_values(
                        canon_stage_queries[s].len(),
                        &mst.values_per_table[pos],
                    )?,
                );
            }
            canon_masked_values.push(m_vals);
        }
        let stage_idx_refs: Vec<&[usize]> = masked_stages
            .iter()
            .map(|s| s.table_indices.as_slice())
            .collect();
        let w = self.width;
        let mut checks: Vec<BlindedLinearCheck<F>> = Vec::new();

        match (&self.inner, proof) {
            (InnerParams::Plain(p), MultiRootProof::DeferredPlainBlinded(dp)) => {
                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_masked_values,
                    context,
                );
                if masked_stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = masked_stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");
                let mut expected_missing = 0usize;
                for u in 0..num_tables {
                    for s in 0..num_stages {
                        if queried_pos[s][u].is_none() {
                            expected_missing += 1;
                        }
                    }
                }
                if dp.masked_cross_evals.len() != expected_missing {
                    return Err(Error("blinded deferred plain cross_evals length mismatch"));
                }
                let mut masked_cs = vec![vec![E::zero(); num_stages]; num_tables];
                let mut otp_cs_terms: Vec<Vec<Vec<(usize, E)>>> =
                    vec![vec![Vec::new(); num_stages]; num_tables];
                let mut cross_cursor = 0usize;
                for u in 0..num_tables {
                    for s in 0..num_stages {
                        if let Some(pos) = queried_pos[s][u] {
                            let mut mc = E::zero();
                            let mut gp = E::one();
                            let mut terms = Vec::new();
                            for (q_idx, m_val) in canon_masked_values[s][pos].iter().enumerate() {
                                let o_off = stage_value_otp_offsets[s][pos][q_idx];
                                for l in 0..w {
                                    mc += gp * E::from_base(m_val[l]);
                                    terms.push((o_off + l, gp));
                                    gp *= gamma;
                                }
                            }
                            masked_cs[u][s] = mc;
                            otp_cs_terms[u][s] = terms;
                        } else {
                            let c_off = alloc_otp_offset(E::D)
                                .map_err(|_| Error("aux cross OTP offset failed"))?;
                            masked_cs[u][s] = dp.masked_cross_evals[cross_cursor];
                            cross_cursor += 1;
                            otp_cs_terms[u][s] =
                                (0..E::D).map(|d| (c_off + d, E::monomial(d))).collect();
                        }
                    }
                }
                child.append_message(b"WHIR deferred cross evals v1", &dp.masked_cross_evals);
                let beta: E = child.get_challenge(b"WHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }
                let mut combined_masked = Vec::with_capacity(num_tables);
                for u in 0..num_tables {
                    let mut cm = E::zero();
                    for s in 0..num_stages {
                        cm += beta_pows[s] * masked_cs[u][s];
                    }
                    combined_masked.push(cm);
                }
                let mask_otp_off = alloc_otp_offset(E::D)
                    .map_err(|_| Error("aux mask OTP offset failed"))?;
                let eval_cube = |all_alphas: &[E]| {
                    let cube_len = 1usize << p.final_vars;
                    let mut acc = vec![E::zero(); cube_len];
                    for s in 0..num_stages {
                        let q_refs: Vec<&[MatrixPair<F>]> =
                            canon_stage_queries[s].iter().map(Vec::as_slice).collect();
                        let stage_cube = self.eval_batched_weights_on_final_cube_with_ntt(
                            self.logical_vars,
                            p.num_vars,
                            p.final_vars,
                            &q_refs,
                            gamma,
                            all_alphas,
                            masked_stages[s].ntt_poly_size,
                        )?;
                        let b = beta_pows[s];
                        for (dst, src) in acc.iter_mut().zip(stage_cube) {
                            *dst += b * src;
                        }
                    }
                    Ok(acc)
                };
                let eta = whir::verify_shared_multi_root_zk_blinded::<F, E, H, _>(
                    p,
                    &mut child,
                    &whir_comms,
                    &combined_masked,
                    dp.sigma_otp,
                    &dp.shared_proof,
                    eval_cube,
                )?;
                let mut terms: Vec<(usize, Vec<F>)> = Vec::new();
                let mut eta_pow = E::one();
                for u in 0..num_tables {
                    for s in 0..num_stages {
                        let scale = eta_pow * beta_pows[s];
                        for &(idx, c) in &otp_cs_terms[u][s] {
                            terms.push((idx, (scale * c).as_base_slice().to_vec()));
                        }
                    }
                    eta_pow *= eta;
                }
                for d in 0..E::D {
                    terms.push((
                        mask_otp_off + d,
                        (eta_pow * E::monomial(d)).as_base_slice().to_vec(),
                    ));
                }
                checks.push(BlindedLinearCheck {
                    terms,
                    rhs: dp.sigma_otp.as_base_slice().to_vec(),
                });
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred WHIR child finish"))?;
                }
                Ok(checks)
            }
            (InnerParams::Lifted(lp), MultiRootProof::DeferredLiftedBlinded(dl)) => {
                let lift_vars = lp.lift_vars;
                let num_rows = lp.num_rows;
                let row_logical_vars = self.logical_vars - lift_vars;
                let eff_layouts = deferred_lift_layouts(
                    layouts_opt,
                    num_tables,
                    num_rows,
                    &canon_stage_queries,
                    w,
                )?;
                let (row_eval_otp_offs, cross_otp_offs, mask_otp_off) = checked_lift_offsets(
                    masked_stages,
                    |stage| &stage.table_indices,
                    &canon_stage_queries,
                    &queried_pos,
                    &eff_layouts,
                    w,
                    E::D,
                    &dl.masked_row_evals,
                    &dl.masked_cross_evals,
                    &mut alloc_otp_offset,
                )
                .map_err(|err| {
                    Error(match err {
                        LiftOffsetError::RowBlocks => "invalid deferred Lift row blocks",
                        LiftOffsetError::Rows(LiftRowMismatch::Stages) => {
                            "blinded deferred lift row_evals stage count mismatch"
                        }
                        LiftOffsetError::Rows(LiftRowMismatch::Tables) => {
                            "blinded deferred lift row_evals table count mismatch"
                        }
                        LiftOffsetError::Rows(LiftRowMismatch::Queries) => {
                            "blinded deferred lift row_evals query count mismatch"
                        }
                        LiftOffsetError::Rows(LiftRowMismatch::Cells) => {
                            "blinded deferred lift row_evals shape mismatch"
                        }
                        LiftOffsetError::CrossBlocks => "invalid deferred Lift cross blocks",
                        LiftOffsetError::Cross => {
                            "blinded deferred lift cross_evals shape mismatch"
                        }
                        LiftOffsetError::Allocation => "aux deferred Lift OTP offset failed",
                    })
                })?;
                let mut canon_masked_row_evals: Vec<Vec<Vec<Vec<F>>>> =
                    Vec::with_capacity(num_stages);
                for s in 0..num_stages {
                    let s_tables = masked_stages[s].table_indices.len();
                    let q_count = canon_stage_queries[s].len();
                    let mut stage_rows = Vec::with_capacity(s_tables);
                    for pos in 0..s_tables {
                        let u = masked_stages[s].table_indices[pos];
                        let pr_count = eff_layouts[u].phys_rows;
                        let mut per_q = Vec::with_capacity(q_count);
                        for q_idx in 0..q_count {
                            let raw_flat = &dl.masked_row_evals[s][pos][q_idx];
                            let phys_masked: Vec<F> =
                                raw_flat.iter().map(|x| x.canonicalized()).collect();
                            let r_off = row_eval_otp_offs[s][pos][q_idx];
                            let top_mats = top_phys_matrices(
                                lift_vars,
                                w,
                                &eff_layouts[u],
                                &canon_stage_queries[s][q_idx][row_logical_vars..],
                            )?;
                            let st_off = stage_value_otp_offsets[s][pos][q_idx];
                            let st_masked = &canon_masked_values[s][pos][q_idx];
                            for out_l in 0..w {
                                let mut rhs_f = -st_masked[out_l];
                                let mut terms = Vec::with_capacity(pr_count * w + 1);
                                terms.push((
                                    st_off + out_l,
                                    E::from_base(-F::one()).as_base_slice().to_vec(),
                                ));
                                for pr in 0..pr_count {
                                    let mat = &top_mats[pr];
                                    for in_l in 0..w {
                                        let m_coeff = mat[out_l * w + in_l];
                                        if !m_coeff.is_zero() {
                                            rhs_f += m_coeff * phys_masked[pr * w + in_l];
                                            terms.push((
                                                r_off + pr * w + in_l,
                                                E::from_base(m_coeff).as_base_slice().to_vec(),
                                            ));
                                        }
                                    }
                                }
                                checks.push(BlindedLinearCheck {
                                    terms,
                                    rhs: E::from_base(rhs_f).as_base_slice().to_vec(),
                                });
                            }
                            per_q.push(phys_masked);
                        }
                        stage_rows.push(per_q);
                    }
                    canon_masked_row_evals.push(stage_rows);
                }

                let mut child = self.begin_deferred_transcript::<H>(
                    parent,
                    &root_digests,
                    &stage_idx_refs,
                    &canon_stage_queries,
                    &canon_masked_values,
                    context,
                );
                if layouts_opt.is_some() {
                    child.append_message(b"LiftWHIR deferred row layouts v1", &eff_layouts);
                }
                if masked_stages.iter().any(|s| s.ntt_poly_size.is_some()) {
                    let stage_ntt: Vec<Option<u64>> = masked_stages
                        .iter()
                        .map(|s| s.ntt_poly_size.map(|n| n as u64))
                        .collect();
                    child.append_message(b"WHIR deferred stage virtual NTT v1", &stage_ntt);
                }
                child.append_message(b"LiftWHIR deferred row evals v1", &canon_masked_row_evals);
                let gamma: E = child.get_challenge(b"WHIR deferred batch gamma v1");

                let mut masked_cs: Vec<Vec<Vec<E>>> = vec![Vec::new(); num_tables];
                let mut otp_cs_terms: Vec<Vec<Vec<Vec<(usize, E)>>>> = vec![Vec::new(); num_tables];
                let mut cross_cursor = 0usize;
                for u in 0..num_tables {
                    let pr_count = eff_layouts[u].phys_rows;
                    masked_cs[u] = vec![vec![E::zero(); pr_count]; num_stages];
                    otp_cs_terms[u] = vec![vec![Vec::new(); pr_count]; num_stages];
                    for s in 0..num_stages {
                        if let Some(pos) = queried_pos[s][u] {
                            let mut gp = E::one();
                            for (q_idx, m_flat) in canon_masked_row_evals[s][pos].iter().enumerate()
                            {
                                let o_off = row_eval_otp_offs[s][pos][q_idx];
                                for l in 0..w {
                                    for r in 0..pr_count {
                                        masked_cs[u][s][r] += gp * m_flat[r * w + l];
                                        otp_cs_terms[u][s][r].push((o_off + r * w + l, gp));
                                    }
                                    gp *= gamma;
                                }
                            }
                        } else {
                            let cv = &dl.masked_cross_evals[cross_cursor];
                            let offsets = &cross_otp_offs[cross_cursor];
                            cross_cursor += 1;
                            for r in 0..pr_count {
                                let c_off = offsets[r];
                                masked_cs[u][s][r] = cv[r];
                                otp_cs_terms[u][s][r] =
                                    (0..E::D).map(|d| (c_off + d, E::monomial(d))).collect();
                            }
                        }
                    }
                }
                child.append_message(b"LiftWHIR deferred cross evals v1", &dl.masked_cross_evals);
                let beta: E = child.get_challenge(b"LiftWHIR deferred stage beta v1");
                let mut beta_pows = Vec::with_capacity(num_stages);
                let mut bp = E::one();
                for _ in 0..num_stages {
                    beta_pows.push(bp);
                    bp *= beta;
                }
                let mut combined_masked = Vec::with_capacity(num_tables);
                for u in 0..num_tables {
                    let pr_count = eff_layouts[u].phys_rows;
                    let mut cm = vec![E::zero(); pr_count];
                    for s in 0..num_stages {
                        let b = beta_pows[s];
                        for r in 0..pr_count {
                            cm[r] += b * masked_cs[u][s][r];
                        }
                    }
                    combined_masked.push(cm);
                }
                let row_challenges = whir::lift_verify_multi_root_blinded::<F, E, H, _>(
                    lp,
                    &mut child,
                    &whir_comms,
                    &combined_masked,
                    dl.y_eval_otp,
                    &dl.lift_proof,
                    |all_alphas| {
                        let cube_len = 1usize << lp.inner.final_vars;
                        let mut acc = vec![E::zero(); cube_len];
                        for s in 0..num_stages {
                            let low_q_refs: Vec<&[MatrixPair<F>]> = canon_stage_queries[s]
                                .iter()
                                .map(|q| &q[..row_logical_vars])
                                .collect();
                            let stage_cube = self.eval_batched_weights_on_final_cube_with_ntt(
                                row_logical_vars,
                                lp.inner.num_vars,
                                lp.inner.final_vars,
                                &low_q_refs,
                                gamma,
                                all_alphas,
                                masked_stages[s].ntt_poly_size,
                            )?;
                            let b = beta_pows[s];
                            for (dst, src) in acc.iter_mut().zip(stage_cube) {
                                *dst += b * src;
                            }
                        }
                        Ok(acc)
                    },
                )?;
                let mut terms: Vec<(usize, Vec<F>)> = Vec::new();
                for d in 0..E::D {
                    terms.push((mask_otp_off + d, E::monomial(d).as_base_slice().to_vec()));
                }
                let mut row_cursor = 0usize;
                for u in 0..num_tables {
                    let pr_count = eff_layouts[u].phys_rows;
                    for r in 0..pr_count {
                        let rc = row_challenges[row_cursor];
                        row_cursor += 1;
                        for s in 0..num_stages {
                            let scale = rc * beta_pows[s];
                            for &(idx, c) in &otp_cs_terms[u][s][r] {
                                terms.push((idx, (scale * c).as_base_slice().to_vec()));
                            }
                        }
                    }
                }
                checks.push(BlindedLinearCheck {
                    terms,
                    rhs: dl.y_eval_otp.as_base_slice().to_vec(),
                });
                if parent.is_classical() {
                    parent
                        .finish_classical_child(&mut child)
                        .map_err(|_| Error("classical deferred LiftWHIR child finish"))?;
                }
                Ok(checks)
            }
            _ => Err(Error(
                "WHIR / LiftWHIR blinded deferred multi-root proof variant mismatch",
            )),
        }
    }
}

// These scans run before the allocator and are extracted by check-hasteboots-lift-budget.
#[derive(Debug, PartialEq, Eq)]
enum LiftRowMismatch {
    Stages,
    Tables,
    Queries,
    Cells,
}

fn lift_cells_fit<F>(queries: &[Vec<F>], cells: usize) -> bool {
    let mut i = 0;
    while i < queries.len() {
        if queries[i].len() != cells {
            return false;
        }
        i += 1;
    }
    true
}

fn lift_table_mismatch<F>(
    tables: &[Vec<Vec<F>>],
    blocks: &[(usize, usize)],
) -> Option<LiftRowMismatch> {
    if tables.len() != blocks.len() {
        return Some(LiftRowMismatch::Tables);
    }
    let mut i = 0;
    while i < tables.len() {
        let (queries, cells) = blocks[i];
        if tables[i].len() != queries {
            return Some(LiftRowMismatch::Queries);
        }
        if !lift_cells_fit(&tables[i], cells) {
            return Some(LiftRowMismatch::Cells);
        }
        i += 1;
    }
    None
}

fn lift_row_mismatch<F>(
    stages: &[Vec<Vec<Vec<F>>>],
    blocks: &[Vec<(usize, usize)>],
) -> Option<LiftRowMismatch> {
    if stages.len() != blocks.len() {
        return Some(LiftRowMismatch::Stages);
    }
    let mut i = 0;
    while i < stages.len() {
        if let Some(err) = lift_table_mismatch(&stages[i], &blocks[i]) {
            return Some(err);
        }
        i += 1;
    }
    None
}

fn lift_cross_fit<E>(values: &[Vec<E>], blocks: &[(usize, usize)]) -> bool {
    if values.len() != blocks.len() {
        return false;
    }
    let mut i = 0;
    while i < values.len() {
        if values[i].len() != blocks[i].0 {
            return false;
        }
        i += 1;
    }
    true
}

// In-stage blocks follow the claim's table order, including non-monotone indices.
fn otp_table_blocks(
    tables: &[usize],
    queries: usize,
    layouts: &[LiftRowLayout],
    width: usize,
) -> Option<Vec<(usize, usize)>> {
    let mut blocks = Vec::with_capacity(tables.len());
    let mut pos = 0;
    while pos < tables.len() {
        let u = tables[pos];
        if u >= layouts.len() {
            return None;
        }
        let Some(cells) = layouts[u].phys_rows.checked_mul(width) else {
            return None;
        };
        blocks.push((queries, cells));
        pos += 1;
    }
    Some(blocks)
}

fn otp_row_blocks<S, Q>(
    stages: &[S],
    indices: impl Fn(&S) -> &[usize],
    queries: &[Vec<Q>],
    layouts: &[LiftRowLayout],
    width: usize,
) -> Option<Vec<Vec<(usize, usize)>>> {
    if stages.len() != queries.len() {
        return None;
    }
    let mut rows = Vec::with_capacity(stages.len());
    let mut s = 0;
    while s < stages.len() {
        let Some(blocks) = otp_table_blocks(indices(&stages[s]), queries[s].len(), layouts, width)
        else {
            return None;
        };
        rows.push(blocks);
        s += 1;
    }
    Some(rows)
}

// Missing claims are serialized in table order and then stage order.
fn otp_cross_table(
    positions: &[Vec<Option<usize>>],
    u: usize,
    block: (usize, usize),
    mut out: Vec<(usize, usize)>,
) -> Option<Vec<(usize, usize)>> {
    let mut s = 0;
    while s < positions.len() {
        if u >= positions[s].len() {
            return None;
        }
        if positions[s][u].is_none() {
            out.push(block);
        }
        s += 1;
    }
    Some(out)
}

fn otp_cross_blocks(
    positions: &[Vec<Option<usize>>],
    layouts: &[LiftRowLayout],
    dim: usize,
) -> Option<Vec<(usize, usize)>> {
    let mut out = Vec::new();
    let mut u = 0;
    while u < layouts.len() {
        let Some(next) = otp_cross_table(positions, u, (layouts[u].phys_rows, dim), out) else {
            return None;
        };
        out = next;
        u += 1;
    }
    Some(out)
}

// A block has a request count and a length in base-field elements.
// Allocate one entry at a time so the callback can reject an oversized block
// before reserving storage proportional to an untrusted count.
fn otp_run<C, Err>(count: usize, len: usize, reserve: &mut C) -> Result<Vec<usize>, Err>
where
    C: FnMut(usize) -> Result<usize, Err>,
{
    let mut offsets = Vec::new();
    let mut i = 0;
    while i < count {
        offsets.push(reserve(len)?);
        i += 1;
    }
    Ok(offsets)
}

fn otp_group<C, Err>(blocks: &[(usize, usize)], reserve: &mut C) -> Result<Vec<Vec<usize>>, Err>
where
    C: FnMut(usize) -> Result<usize, Err>,
{
    let mut offsets = Vec::with_capacity(blocks.len());
    let mut i = 0;
    while i < blocks.len() {
        let (count, len) = blocks[i];
        offsets.push(otp_run(count, len, reserve)?);
        i += 1;
    }
    Ok(offsets)
}

fn lift_otp_offsets<C, Err>(
    rows: &[Vec<(usize, usize)>],
    crosses: &[(usize, usize)],
    dim: usize,
    reserve: &mut C,
) -> Result<(Vec<Vec<Vec<usize>>>, Vec<Vec<usize>>, usize), Err>
where
    C: FnMut(usize) -> Result<usize, Err>,
{
    let mut offsets = Vec::with_capacity(rows.len());
    let mut i = 0;
    while i < rows.len() {
        offsets.push(otp_group(&rows[i], reserve)?);
        i += 1;
    }
    let cross = otp_group(crosses, reserve)?;
    let mask = reserve(dim)?;
    Ok((offsets, cross, mask))
}

#[derive(Debug, PartialEq, Eq)]
enum LiftOffsetError {
    RowBlocks,
    Rows(LiftRowMismatch),
    CrossBlocks,
    Cross,
    Allocation,
}

// Extracted as a single function so malformed shapes cannot consume OTP slots.
// Preserve the early stage-count error even if the layouts are invalid.
#[allow(clippy::too_many_arguments)]
fn checked_lift_offsets<S, Q, F, E, C, Err>(
    stages: &[S],
    indices: impl Fn(&S) -> &[usize],
    queries: &[Vec<Q>],
    positions: &[Vec<Option<usize>>],
    layouts: &[LiftRowLayout],
    width: usize,
    dim: usize,
    rows: &[Vec<Vec<Vec<F>>>],
    crosses: &[Vec<E>],
    reserve: &mut C,
) -> Result<(Vec<Vec<Vec<usize>>>, Vec<Vec<usize>>, usize), LiftOffsetError>
where
    C: FnMut(usize) -> Result<usize, Err>,
{
    if rows.len() != stages.len() {
        return Err(LiftOffsetError::Rows(LiftRowMismatch::Stages));
    }
    let Some(row_blocks) = otp_row_blocks(stages, indices, queries, layouts, width) else {
        return Err(LiftOffsetError::RowBlocks);
    };
    if let Some(err) = lift_row_mismatch(rows, &row_blocks) {
        return Err(LiftOffsetError::Rows(err));
    }
    let Some(cross_blocks) = otp_cross_blocks(positions, layouts, dim) else {
        return Err(LiftOffsetError::CrossBlocks);
    };
    if !lift_cross_fit(crosses, &cross_blocks) {
        return Err(LiftOffsetError::Cross);
    }
    match lift_otp_offsets(&row_blocks, &cross_blocks, dim, reserve) {
        Ok(offsets) => Ok(offsets),
        Err(_) => Err(LiftOffsetError::Allocation),
    }
}

// One stage at a time so a duplicate is detected within that stage only.
// A missing position is exactly a cross claim for the corresponding table.
fn stage_positions(indices: &[usize], tables: usize) -> Option<Vec<Option<usize>>> {
    if indices.is_empty() || indices.len() > tables {
        return None;
    }
    let mut slots = Vec::with_capacity(tables);
    while slots.len() < tables {
        slots.push(None);
    }
    let mut i = 0;
    while i < indices.len() {
        let table = indices[i];
        if table >= tables || slots[table].is_some() {
            return None;
        }
        slots[table] = Some(i);
        i += 1;
    }
    Some(slots)
}

// Shared by stage, query and value canonicalization. The loop is extracted
// by check-hasteboots-lift-budget, including the first error return.
fn map_queries<Q, T, E, C>(queries: &[Q], canonicalize: C) -> Result<Vec<T>, E>
where
    C: Fn(&Q) -> Result<T, E>,
{
    let mut out = Vec::with_capacity(queries.len());
    let mut i = 0;
    while i < queries.len() {
        out.push(canonicalize(&queries[i])?);
        i += 1;
    }
    Ok(out)
}

// Compare rows * (queries * width - 1 + stages - 1) with 2^48
// without multiplying untrusted dimensions. Extracted by check-hasteboots-lift-budget.
fn lift_stage_fits(rows: u64, queries: u64, width: u64, stages: u64) -> bool {
    if rows == 0 || queries == 0 || width == 0 || stages == 0 {
        return false;
    }
    let limit = 281474976710656u64 / rows;
    let t = stages - 1;
    if t > limit {
        return false;
    }
    width <= (limit - t + 1) / queries
}

// Keep the traversal explicit so Aeneas can verify the entire short-circuit loop.
fn lift_stages_fit<Q>(rows: usize, queries: &[Vec<Q>], width: usize) -> bool {
    let mut i = 0;
    while i < queries.len() {
        if !lift_stage_fits(
            rows as u64,
            queries[i].len() as u64,
            width as u64,
            queries.len() as u64,
        ) {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
fn lift_pad_write<T: Copy>(dst: &mut Vec<T>, i: usize, lanes: usize, src: &[T]) {
    let start = i * lanes;
    dst[start..start + src.len()].copy_from_slice(src);
}

fn lift_pad_cells<T: Copy>(
    values: &[T],
    cells: usize,
    width: usize,
    lanes: usize,
    zero: T,
) -> Option<Vec<T>> {
    if width > lanes {
        return None;
    }
    let Some(len) = cells.checked_mul(lanes) else {
        return None;
    };
    if values.len() != cells * width {
        return None;
    }
    let mut out = vec![zero; len];
    let mut i = 0;
    while i < cells {
        lift_pad_write(&mut out, i, lanes, lift_read(values, i, width));
        i += 1;
    }
    Some(out)
}

// The canonical table travels with the exact physical buffer derived from it.
fn prepare_lift_input<F: Field, Z: Fn(&[F]) -> bool, E: Fn(&[F], &[F]) -> bool>(
    table: PackedTable<F>,
    layout: &LiftRowLayout,
    cells: usize,
    lanes: usize,
    row_len: usize,
    is_zero: &Z,
    equal: &E,
) -> Result<(PackedTable<F>, Vec<F>), LiftExtractError> {
    let packed = if table.width() == lanes {
        let Some(size) = cells.checked_mul(lanes) else {
            return Err(LiftExtractError::Length);
        };
        if table.values().len() != size {
            return Err(LiftExtractError::Length);
        }
        lift_extract(layout, table.values(), row_len, F::zero(), is_zero, equal)
    } else {
        let Some(padded) = lift_pad_cells(table.values(), cells, table.width(), lanes, F::zero())
        else {
            return Err(LiftExtractError::Length);
        };
        lift_extract(layout, &padded, row_len, F::zero(), is_zero, equal)
    };
    match packed {
        Ok(evals) => Ok((table, evals)),
        Err(e) => Err(e),
    }
}

// Layout admission guarantees coverage, so every physical slot is filled.
fn first_lift_rows(layout: &LiftRowLayout) -> Vec<usize> {
    let mut first = vec![usize::MAX; layout.phys_rows];
    let mut i = 0;
    while i < layout.row_map.len() {
        let entry = layout.row_map[i];
        if let Some(p) = entry {
            if first[p] == usize::MAX {
                first[p] = i;
            }
        }
        i += 1;
    }
    first
}

#[inline]
fn lift_source_row<'a, T>(
    full: &'a [T],
    first: &[usize],
    physical: usize,
    cells: usize,
    width: usize,
) -> &'a [T] {
    lift_read(full, first[physical], cells * width)
}

// Separate dense and custom totals for the extracted overflow proofs.
fn lift_row_total(layouts: &[LiftRowLayout]) -> Option<usize> {
    let mut total = 0usize;
    let mut i = 0;
    while i < layouts.len() {
        let rows = layouts[i].phys_rows;
        if rows > usize::MAX - total {
            return None;
        }
        total += rows;
        i += 1;
    }
    Some(total)
}

fn dense_row_total(num_rows: usize, num_tables: usize) -> Option<usize> {
    num_rows.checked_mul(num_tables)
}

enum LiftLayoutError {
    Empty,
    Shape,
    Overflow,
    Budget,
    Map(LiftMapIssue),
}

fn logical_rows_fit(layouts: &[LiftRowLayout], num_rows: usize) -> bool {
    let mut i = 0;
    while i < layouts.len() {
        if layouts[i].row_map.len() != num_rows {
            return false;
        }
        i += 1;
    }
    true
}

fn check_lift_layouts<Q>(
    layouts: Option<&[LiftRowLayout]>,
    num_tables: usize,
    num_rows: usize,
    queries: &[Vec<Q>],
    width: usize,
) -> Result<(), LiftLayoutError> {
    if num_tables == 0 || num_rows == 0 || queries.is_empty() {
        return Err(LiftLayoutError::Empty);
    }
    let total = if let Some(ls) = layouts {
        if ls.len() != num_tables || !logical_rows_fit(ls, num_rows) {
            return Err(LiftLayoutError::Shape);
        }
        lift_row_total(ls)
    } else {
        dense_row_total(num_rows, num_tables)
    };
    let Some(rows) = total else {
        return Err(LiftLayoutError::Overflow);
    };
    // Each of the two deferred batches gets 2^39 physical rows in the
    // shared 80-bit soundness budget. Count after deduplication.
    if rows as u64 > 549_755_813_888 {
        return Err(LiftLayoutError::Budget);
    }
    if !lift_stages_fit(rows, queries, width) {
        return Err(LiftLayoutError::Budget);
    }
    Ok(())
}

fn admit_lift_layouts<Q>(
    layouts: Option<&[LiftRowLayout]>,
    num_tables: usize,
    num_rows: usize,
    queries: &[Vec<Q>],
    width: usize,
) -> Result<(), LiftLayoutError> {
    if let Err(err) = check_lift_layouts(layouts, num_tables, num_rows, queries, width) {
        return Err(err);
    }
    if let Some(ls) = layouts {
        if let Some(issue) = lift_maps_issue(ls) {
            return Err(LiftLayoutError::Map(issue));
        }
    }
    Ok(())
}

fn deferred_lift_layouts<'a, Q>(
    layouts: Option<&'a [LiftRowLayout]>,
    num_tables: usize,
    num_rows: usize,
    queries: &[Vec<Q>],
    width: usize,
) -> Result<std::borrow::Cow<'a, [LiftRowLayout]>, Error> {
    admit_lift_layouts(layouts, num_tables, num_rows, queries, width).map_err(|e| match e {
        LiftLayoutError::Empty => Error("empty deferred LiftWHIR dimensions"),
        LiftLayoutError::Shape => Error("deferred LiftWHIR layout mismatch"),
        LiftLayoutError::Overflow => Error("deferred LiftWHIR row count overflow"),
        LiftLayoutError::Budget => Error("deferred LiftWHIR stage exceeds batching budget"),
        LiftLayoutError::Map(issue) => issue.error(),
    })?;
    match layouts {
        Some(ls) => Ok(std::borrow::Cow::Borrowed(ls)),
        None => Ok(std::borrow::Cow::Owned(vec![
            LiftRowLayout::dense(num_rows);
            num_tables
        ])),
    }
}

/// A low query acts identically on each contiguous block of 256 four-lane cells.
/// Its four transposed rows occupy 32 KiB over Goldilocks. Keep the high
/// matrices in query order (MatrixQuerySplit.foldAll_eq_block_dots in Lean).
const BLOCK_VARS: usize = 8;
const BLOCK_WIDTH: usize = 4;
const BLOCK_WORDS: usize = BLOCK_WIDTH << BLOCK_VARS;

fn fold_block_dots<F: Field>(row: &[F], weights: &[Vec<F>]) -> Vec<F> {
    debug_assert_eq!(row.len() % BLOCK_WORDS, 0);
    debug_assert_eq!(weights.len(), BLOCK_WIDTH);
    let mut folded = Vec::with_capacity(row.len() >> BLOCK_VARS);
    for block in row.chunks_exact(BLOCK_WORDS) {
        for lane in weights {
            debug_assert_eq!(lane.len(), BLOCK_WORDS);
            folded.push(F::wide_dot_slice(block, lane));
        }
    }
    folded
}

fn block_query<F: NTTField>(
    query: &[MatrixPair<F>],
    poly_size: Option<usize>,
) -> Result<Vec<Vec<F>>, Error> {
    let mut weights =
        build_base_query_lane_weights(BLOCK_VARS, BLOCK_WIDTH, &query[..BLOCK_VARS]);
    if let Some(n) = poly_size {
        for lane in &mut weights {
            apply_ntt_transpose_to_base_weights(n, lane)?;
        }
    }
    Ok(weights)
}

fn use_block_dots(w: usize, queries: usize, vars: usize, poly_size: Option<usize>) -> bool {
    w == BLOCK_WIDTH && queries == 1 && vars >= 12 && poly_size.is_none_or(|n| n <= BLOCK_WORDS)
}

/// Inputs are canonicalized and the optional polynomial size has already
/// been checked to be a power of two. Each transform fits within a block.
fn block_stage_rows<F, E, H>(
    states: &[&whir::LiftState<F, E, H>],
    tasks: &[(usize, usize, usize)],
    row_len: usize,
    query: &[MatrixPair<F>],
    poly_size: Option<usize>,
) -> Result<Vec<Vec<Vec<F>>>, Error>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    use rayon::prelude::*;
    let weights = block_query(query, poly_size)?;
    let u8_lut = whir::make_u8_lut::<F>();
    tasks
        .par_iter()
        .map(|&(_, u, pr)| {
            let row = states[u].row_as_cow(pr, row_len, &u8_lut);
            let folded = fold_block_dots(&row, &weights);
            PackedTable::evaluate_slice(
                query.len() - BLOCK_VARS,
                BLOCK_WIDTH,
                &folded,
                &query[BLOCK_VARS..],
            )
            .map(|value| vec![value])
            .map_err(|_| Error("deferred lift row evaluation"))
        })
        .collect()
}

/// Missing claims in transcript order (table, stage, physical row). Calculate
/// all missing stages together while each row is in cache. Masking stays serial.
fn missing_stage_evaluations<F, E, H>(
    states: &[&whir::LiftState<F, E, H>],
    queried: &[Vec<Option<usize>>],
    weights: &[Vec<E>],
    row_len: usize,
) -> Vec<Vec<E>>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    use rayon::prelude::*;
    let u8_lut = whir::make_u8_lut::<F>();
    states
        .par_iter()
        .zip(queried.par_iter())
        .map(|(state, positions)| {
            let missing: Vec<_> = positions
                .iter()
                .zip(weights)
                .filter_map(|(pos, ws)| pos.is_none().then_some(ws.as_slice()))
                .collect();
            if missing.is_empty() {
                return Vec::new();
            }
            let rows: Vec<_> = (0..state.phys_rows)
                .into_par_iter()
                .map(|r| state.dot_base_multi_row(r, row_len, &missing, &u8_lut))
                .collect();
            (0..missing.len())
                .map(|stage| rows.iter().map(|values| values[stage]).collect())
                .collect::<Vec<Vec<E>>>()
        })
        .collect::<Vec<_>>()
        .into_iter()
        .flatten()
        .collect()
}

/// Compute per-physical-row `w x w` linear fold matrices `M_phys[pr]` such that
/// `PackedTable::evaluate_slice(lift_vars, w, expand(phys_flat), top_query)[out_l]`
/// equals `sum_{pr, in_l} M_phys[pr][out_l * w + in_l] * phys_flat[pr * w + in_l]`.
fn top_phys_matrices<F: Field>(
    lift_vars: usize,
    w: usize,
    layout: &whir::LiftRowLayout,
    top_query: &[MatrixPair<F>],
) -> Result<Vec<Vec<F>>, Error> {
    if top_query.len() != lift_vars {
        return Err(Error("top_phys_matrices lift_vars mismatch"));
    }
    let mut le_mats: Vec<Matrix<F>> = vec![Matrix::identity(w).map_err(|_| Error("identity"))?];
    for pair in top_query {
        let cur_len = le_mats.len();
        let mut next = Vec::with_capacity(cur_len * 2);
        for m in &le_mats {
            next.push(pair.zero.mul(m).map_err(|_| Error("top matrix mul"))?);
        }
        for m in &le_mats {
            next.push(pair.one.mul(m).map_err(|_| Error("top matrix mul"))?);
        }
        le_mats = next;
    }
    let mut phys_mats = vec![vec![F::zero(); w * w]; layout.phys_rows];
    for (lr, &entry) in layout.row_map.iter().enumerate() {
        if let Some(pr) = entry {
            for (dst, &v) in phys_mats[pr].iter_mut().zip(le_mats[lr].values()) {
                *dst += v;
            }
        }
    }
    Ok(phys_mats)
}

#[inline]
fn copy_coordinate<T: Copy, U: Copy, M: Fn(T, U) -> U>(src: &[T], dst: &mut [U], write: M) {
    let mut i = 0;
    while i < dst.len() {
        dst[i] = write(src[i], dst[i]);
        i += 1;
    }
}

trait LaneTransform<F> {
    fn apply(&self, lane: &mut [F]);
}

impl<F, T: Fn(&mut [F])> LaneTransform<F> for T {
    #[inline]
    fn apply(&self, lane: &mut [F]) {
        self(lane);
    }
}

// Each transform reads and replaces just one coordinate. The next gather
// overwrites the entire scratch lane before the transform sees it.
#[inline]
fn sweep_coordinates<
    F: Copy,
    E: Copy,
    R: Fn(E, usize) -> F,
    W: Fn(E, usize, F) -> E,
    M: LaneTransform<F>,
>(
    buf: &mut [E],
    lane: &mut [F],
    degree: usize,
    read: R,
    write: W,
    transform: M,
) {
    let mut d = 0;
    while d < degree {
        copy_coordinate(buf, lane, |v, _| read(v, d));
        transform.apply(lane);
        copy_coordinate(lane, buf, |v, old| write(old, d, v));
        d += 1;
    }
}

#[inline]
fn ntt_coordinates<F: Field, E: AbstractExtensionField<F>>(
    buf: &mut [E],
    transform: impl Fn(&mut [F]),
) {
    let mut lane = vec![F::zero(); buf.len()];
    sweep_coordinates(
        buf,
        &mut lane,
        E::D,
        |v, d| v.as_base_slice()[d],
        |old, d, v| old.with_base_component(d, v),
        transform,
    );
}

/// Apply native forward `NTT_N` coordinate-wise to an extension-field slice of length `N`.
fn ntt_forward_ext<F, E>(poly_size: usize, buf: &mut [E]) -> Result<(), Error>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
{
    use algebra::transformation::AbstractNTT;
    debug_assert_eq!(buf.len(), poly_size);
    let log_n = poly_size.ilog2();
    F::init_ntt_table(log_n).map_err(|_| Error("Virtual-NTT init failed"))?;
    let native = F::get_ntt_table(log_n).map_err(|_| Error("Virtual-NTT table missing"))?;
    ntt_coordinates::<F, E>(buf, |lane| native.transform_slice(lane));
    Ok(())
}

/// Finish an inverse NTT in place. Read both inputs before writing either
/// output so the midpoint of an even-length lane is scaled only once.
#[inline]
fn transpose_lane<T: Copy, M: Fn(T, T) -> T>(
    lane: &mut [T],
    scale: T,
    neg_scale: T,
    mul: M,
) {
    lane[0] = mul(lane[0], scale);
    let mut left = 1;
    let mut right = lane.len() - 1;
    while left <= right {
        let a = mul(lane[left], neg_scale);
        let b = mul(lane[right], neg_scale);
        lane[left] = b;
        lane[right] = a;
        left += 1;
        right -= 1;
    }
}

/// Apply exact transpose `NTT_N^T` coordinate-wise to an extension-field slice of length `N`.
///
/// For negacyclic NTT `A[i, j] = psi^{(2*bitrev(i) + 1) * j}` (`psi^N = -1`):
/// - `(A^T * x)[0] =  N * (A^{-1} * x)[0]`
/// - `(A^T * x)[j] = -N * (A^{-1} * x)[N - j]` for `1 <= j < N`.
fn ntt_transpose_ext<F, E>(log_n: u32, buf: &mut [E]) -> Result<(), Error>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
{
    use algebra::transformation::AbstractNTT;
    let poly_size = buf.len();
    debug_assert_eq!(poly_size, 1usize << log_n);
    let native = F::get_ntt_table(log_n).map_err(|_| Error("Virtual-NTT table missing"))?;
    let n_scalar = F::from(poly_size);
    let neg_n_scalar = -n_scalar;
    ntt_coordinates::<F, E>(buf, |lane| {
        native.inverse_transform_slice(lane);
        transpose_lane(lane, n_scalar, neg_n_scalar, |a, b| a * b);
    });
    Ok(())
}

trait QueryLaneStep<F, P> {
    fn expand(&self, pair: &P, src: &[F], dst: &mut [F]);
}

impl<F, P, T: Fn(&P, &[F], &mut [F])> QueryLaneStep<F, P> for T {
    #[inline]
    fn expand(&self, pair: &P, src: &[F], dst: &mut [F]) {
        self(pair, src, dst);
    }
}

#[inline]
fn build_query_lane<F: Copy, P, T: QueryLaneStep<F, P>>(
    row_logical_vars: usize,
    w: usize,
    lane: usize,
    q: &[P],
    zero: F,
    one: F,
    step: T,
) -> Vec<F> {
    let len = (1usize << row_logical_vars) * w;
    let mut buf_a = vec![zero; len];
    let mut buf_b = vec![zero; len];
    buf_a[lane] = one;
    let mut used = w;
    let mut i = q.len();
    while i > 0 {
        i -= 1;
        let next = used * 2;
        step.expand(&q[i], &buf_a[0..used], &mut buf_b[0..next]);
        std::mem::swap(&mut buf_a, &mut buf_b);
        used = next;
    }
    buf_a
}

#[inline]
fn query_dot_pair<F: Copy, M: Fn(F, F, F) -> F>(
    row: &[F],
    m0: &[F],
    m1: &[F],
    j: usize,
    zero: F,
    mac: M,
) -> (F, F) {
    let w = row.len();
    let mut a0 = zero;
    let mut a1 = zero;
    let mut r = 0;
    while r < w {
        let x = row[r];
        let index = r * w + j;
        a0 = mac(a0, x, m0[index]);
        a1 = mac(a1, x, m1[index]);
        r += 1;
    }
    (a0, a1)
}

#[inline]
fn expand_query_rows<F: Copy, E: Fn(&[F], usize) -> (F, F)>(
    w: usize,
    src: &[F],
    dst: &mut [F],
    entry: E,
) {
    let mut start = 0;
    while start < src.len() {
        let end = start + w;
        let row = &src[start..end];
        let mut j = 0;
        while j < w {
            let (a0, a1) = entry(row, j);
            let index = 2 * start + j;
            dst[index] = a0;
            dst[index + w] = a1;
            j += 1;
        }
        start = end;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum QueryKernel<'a, F> {
    Dense(&'a [F], &'a [F]),
    Scalar(F, F),
    Zero,
}

#[inline]
fn scalar_row<F: Copy, E: Fn(F, F) -> bool>(
    vals: &[F],
    w: usize,
    i: usize,
    diag: F,
    zero: F,
    equal: &E,
) -> bool {
    let mut j = 0;
    while j < w {
        let expected = if i == j { diag } else { zero };
        if !equal(vals[i * w + j], expected) {
            return false;
        }
        j += 1;
    }
    true
}

#[inline]
fn scalar_diagonal<F: Copy, E: Fn(F, F) -> bool>(
    vals: &[F],
    w: usize,
    zero: F,
    equal: &E,
) -> Option<F> {
    let diag = vals[0];
    let mut i = 0;
    while i < w {
        if !scalar_row(vals, w, i, diag, zero, equal) {
            return None;
        }
        i += 1;
    }
    Some(diag)
}

#[inline]
fn query_kernel<'a, F: Copy, E: Fn(F, F) -> bool>(
    m0: &'a [F],
    m1: &'a [F],
    w: usize,
    zero: F,
    equal: E,
) -> QueryKernel<'a, F> {
    let Some(c0) = scalar_diagonal(m0, w, zero, &equal) else {
        return QueryKernel::Dense(m0, m1);
    };
    let Some(c1) = scalar_diagonal(m1, w, zero, &equal) else {
        return QueryKernel::Dense(m0, m1);
    };
    if equal(c0, zero) && equal(c1, zero) {
        QueryKernel::Zero
    } else {
        QueryKernel::Scalar(c0, c1)
    }
}

/// Build the `w` base-field linear functional weight vectors `[W_{q, 0}, ..., W_{q, w-1}]`
/// (each of length `2^{row_logical_vars} * w`) such that for any contiguous `row` slice,
/// `<row, W_{q, l}> == PackedTable::evaluate_slice(row_logical_vars, w, row, q)[l]`.
fn build_base_query_lane_weights<F: Field>(
    row_logical_vars: usize,
    w: usize,
    q: &[MatrixPair<F>],
) -> Vec<Vec<F>> {
    use rayon::prelude::*;
    // Each query pair has the same classification for all w output lanes.
    let kernels: Vec<_> = q
        .iter()
        .map(|pair| {
            query_kernel(
                pair.zero.values(),
                pair.one.values(),
                w,
                F::zero(),
                |x, y| x == y,
            )
        })
        .collect();
    let expand = |kernel: &QueryKernel<'_, F>, src: &[F], dst: &mut [F]| match *kernel {
        QueryKernel::Zero => dst.fill(F::zero()),
        QueryKernel::Scalar(c0, c1) => {
            expand_query_rows(w, src, dst, |row, j| (row[j] * c0, row[j] * c1));
        }
        QueryKernel::Dense(m0, m1) => {
            expand_query_rows(w, src, dst, |row, j| {
                query_dot_pair(row, m0, m1, j, F::zero(), |mut acc, x, y| {
                    acc += x * y;
                    acc
                })
            });
        }
    };
    (0..w)
        .into_par_iter()
        .map(|lane| {
            build_query_lane(
                row_logical_vars,
                w,
                lane,
                &kernels,
                F::zero(),
                F::one(),
                expand,
            )
        })
        .collect()
}

/// Validate the block shape before table initialization or mutation.
#[inline]
fn weight_block_plan(poly_size: usize, len: usize) -> Option<(u32, bool)> {
    if poly_size == 0 {
        return None;
    }
    let log_n = usize::BITS - 1 - poly_size.leading_zeros();
    let block = 1usize << log_n;
    if block != poly_size || len % block != 0 {
        return None;
    }
    Some((log_n, len >= 4096))
}

/// Apply `(I ⊗ NTT_N^T)` in parallel to every `poly_size`-element block of a base-field weight slice.
fn apply_ntt_transpose_to_base_weights<F: NTTField>(
    poly_size: usize,
    weights: &mut [F],
) -> Result<(), Error> {
    use algebra::transformation::AbstractNTT;
    use rayon::prelude::*;
    let Some((log_n, parallel)) = weight_block_plan(poly_size, weights.len()) else {
        return Err(Error("Virtual-NTT base weight length not divisible by polynomial size"));
    };
    F::init_ntt_table(log_n).map_err(|_| Error("Virtual-NTT init failed"))?;
    let n_scalar = F::from(poly_size);
    let neg_n_scalar = -n_scalar;
    let xform = |chunk: &mut [F]| -> Result<(), Error> {
        let native = F::get_ntt_table(log_n).map_err(|_| Error("Virtual-NTT table missing"))?;
        native.inverse_transform_slice(chunk);
        transpose_lane(chunk, n_scalar, neg_n_scalar, |a, b| a * b);
        Ok(())
    };
    if parallel {
        weights.par_chunks_exact_mut(poly_size).try_for_each(xform)
    } else {
        weights.chunks_exact_mut(poly_size).try_for_each(xform)
    }
}

/// Apply `(I ⊗ NTT_N^T)` in parallel to every `poly_size`-element block of a weight vector.
fn apply_ntt_transpose_to_weights<F, E>(poly_size: usize, weights: &mut [E]) -> Result<(), Error>
where
    F: NTTField,
    E: AbstractExtensionField<F>,
{
    use rayon::prelude::*;
    let Some((log_n, parallel)) = weight_block_plan(poly_size, weights.len()) else {
        return Err(Error("Virtual-NTT weight length not divisible by polynomial size"));
    };
    F::init_ntt_table(log_n).map_err(|_| Error("Virtual-NTT init failed"))?;
    if parallel {
        weights
            .par_chunks_exact_mut(poly_size)
            .try_for_each(|chunk| ntt_transpose_ext::<F, E>(log_n, chunk))
    } else {
        weights
            .chunks_exact_mut(poly_size)
            .try_for_each(|chunk| ntt_transpose_ext::<F, E>(log_n, chunk))
    }
}

/// Fold `cells_per_poly` extension-field width-`w` cells through `low_pairs = query[0..low_vars]`
/// (left-multiplying each pair `(2c, 2c+1)` by `(pair.zero, pair.one)`), returning a length-`w` column.
fn fold_ext_cells_with_pairs<F, E>(
    values: &[E],
    w: usize,
    low_pairs: &[MatrixPair<F>],
) -> Vec<E>
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    let mut cur = values.to_vec();
    for pair in low_pairs {
        let cells = cur.len() / (2 * w);
        let m0 = pair.zero.values();
        let m1 = pair.one.values();
        let mut next = vec![E::zero(); cells * w];
        for c in 0..cells {
            let v0 = &cur[(2 * c) * w..(2 * c + 1) * w];
            let v1 = &cur[(2 * c + 1) * w..(2 * c + 2) * w];
            let dst = &mut next[c * w..(c + 1) * w];
            for i in 0..w {
                let mut acc = E::zero();
                let r0 = &m0[i * w..(i + 1) * w];
                let r1 = &m1[i * w..(i + 1) * w];
                for j in 0..w {
                    acc += v0[j] * r0[j] + v1[j] * r1[j];
                }
                dst[i] = acc;
            }
        }
        cur = next;
    }
    debug_assert_eq!(cur.len(), w);
    cur
}

#[derive(Clone, Copy)]
enum ExtensionSide<'a, F> {
    Fill,
    Scale(F),
    Matrix(&'a [F]),
}

#[inline]
fn extension_work<F: Copy, C: Fn(F, F) -> bool>(
    kernel: QueryKernel<'_, F>,
    cells: usize,
    zero: F,
    equal: C,
) -> Option<(bool, ExtensionSide<'_, F>, ExtensionSide<'_, F>)> {
    match kernel {
        QueryKernel::Zero => None,
        QueryKernel::Scalar(a, b) => {
            let left = if equal(a, zero) {
                ExtensionSide::Fill
            } else {
                ExtensionSide::Scale(a)
            };
            let right = if equal(b, zero) {
                ExtensionSide::Fill
            } else {
                ExtensionSide::Scale(b)
            };
            Some((cells >= 2048, left, right))
        }
        QueryKernel::Dense(a, b) => Some((
            cells >= 1024,
            ExtensionSide::Matrix(a),
            ExtensionSide::Matrix(b),
        )),
    }
}

#[inline]
fn extension_side_into<F: Copy, E: Copy, M: Fn(E, F) -> E, A: Fn(E, E) -> E>(
    row: &[E],
    side: ExtensionSide<'_, F>,
    out: &mut [E],
    zero: E,
    mul: M,
    add: A,
) {
    match side {
        ExtensionSide::Fill => out.fill(zero),
        ExtensionSide::Scale(c) => {
            let mut j = 0;
            while j < row.len() {
                out[j] = mul(row[j], c);
                j += 1;
            }
        }
        ExtensionSide::Matrix(vals) => {
            out.fill(zero);
            let w = row.len();
            let mut i = 0;
            while i < w {
                let r = row[i];
                let matrix_row = &vals[i * w..(i + 1) * w];
                let mut j = 0;
                while j < w {
                    out[j] = add(out[j], mul(r, matrix_row[j]));
                    j += 1;
                }
                i += 1;
            }
        }
    }
}

trait WeightExpansion<T, E> {
    fn expand(&self, pair: &T, cells: usize, src: &[E], dst: &mut [E]);
}

impl<T, E, M: Fn(&T, usize, &[E], &mut [E])> WeightExpansion<T, E> for M {
    #[inline]
    fn expand(&self, pair: &T, cells: usize, src: &[E], dst: &mut [E]) {
        self(pair, cells, src, dst);
    }
}

#[inline]
fn expand_weight_query<T, E, M: WeightExpansion<T, E>>(
    pairs: &[T],
    w: usize,
    mut cells: usize,
    buf_a: &mut Vec<E>,
    buf_b: &mut Vec<E>,
    expand: M,
) -> usize {
    let mut end = pairs.len();
    while end > 0 {
        end -= 1;
        let next = cells * 2;
        expand.expand(&pairs[end], cells, &buf_a[..cells * w], &mut buf_b[..next * w]);
        std::mem::swap(buf_a, buf_b);
        cells = next;
    }
    cells
}

#[inline]
fn copy_weight_lane<E: Copy>(dst: &mut [E], row: &[E]) {
    dst[..row.len()].copy_from_slice(row);
}

#[inline]
fn batch_seed_into<F: Copy, E: Copy, S: Fn(E, F) -> E, A: Fn(E, E) -> E, M: Fn(E, E) -> E>(
    values: &[F],
    buffer: &mut [E],
    w: usize,
    mut power: E,
    mut claim: E,
    gamma: E,
    scale: S,
    add: A,
    mul: M,
) -> (E, E) {
    let dst = &mut buffer[..w];
    let mut i = 0;
    while i < values.len() {
        dst[i] = power;
        claim = add(claim, scale(power, values[i]));
        power = mul(power, gamma);
        i += 1;
    }
    (power, claim)
}

#[inline]
fn extension_pair_into<F: Copy, E: Copy, M: Fn(E, F) -> E + Copy, A: Fn(E, E) -> E + Copy>(
    row: &[E],
    sides: (ExtensionSide<'_, F>, ExtensionSide<'_, F>),
    out: &mut [E],
    zero: E,
    mul: M,
    add: A,
) {
    let (out0, out1) = out.split_at_mut(row.len());
    extension_side_into(row, sides.0, out0, zero, mul, add);
    extension_side_into(row, sides.1, out1, zero, mul, add);
}

fn expand_extension_rows<F: Field, E: AbstractExtensionField<F>>(
    pair: &MatrixPair<F>,
    w: usize,
    cells: usize,
    src: &[E],
    dst: &mut [E],
) {
    use rayon::prelude::*;
    let kernel = query_kernel(
        pair.zero.values(),
        pair.one.values(),
        w,
        F::zero(),
        |a, b| a == b,
    );
    let Some((parallel, left, right)) = extension_work(kernel, cells, F::zero(), |a, b| a == b)
    else {
        dst.fill(E::zero());
        return;
    };
    let apply = |(out, row): (&mut [E], &[E])| {
        extension_pair_into(row, (left, right), out, E::zero(), |x, c| x * c, |x, y| x + y);
    };
    if parallel {
        dst.par_chunks_exact_mut(2 * w)
            .zip(src.par_chunks_exact(w))
            .for_each(apply);
    } else {
        dst.chunks_exact_mut(2 * w)
            .zip(src.chunks_exact(w))
            .for_each(apply);
    }
}

/// Compute `row^T * M` where `row` has length `W` in `E` and `M` is a `W x W` matrix in `F`.
fn row_mul_base_matrix<F, E>(row: &[E], m: &Matrix<F>) -> Vec<E>
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    let w = row.len();
    let mut out = vec![E::zero(); w];
    let vals = m.values();
    for i in 0..w {
        let r = row[i];
        let row_slice = &vals[i * w..(i + 1) * w];
        for j in 0..w {
            out[j] += r * row_slice[j];
        }
    }
    out
}

/// Compute `((1 - r) * M_0 + r * M_1) * col` where `col` has length `W` in `E`.
fn combined_matrix_mul_col<F, E>(pair: &MatrixPair<F>, r: E, col: &[E]) -> Vec<E>
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    let w = col.len();
    let one_minus_r = E::one() - r;
    let m0 = pair.zero.values();
    let m1 = pair.one.values();
    let mut out = vec![E::zero(); w];
    for i in 0..w {
        let mut acc0 = E::zero();
        let mut acc1 = E::zero();
        let base = i * w;
        for j in 0..w {
            let c = col[j];
            acc0 += c * m0[base + j];
            acc1 += c * m1[base + j];
        }
        out[i] = one_minus_r * acc0 + r * acc1;
    }
    out
}

/// Build `[eq(bits(l), alphas) for l in 0..width]` where bit 0 is `alphas[0]`.
fn build_eq_vec<E: Field>(alphas: &[E], width: usize) -> Vec<E> {
    let mut buf = vec![E::zero(); 1usize << alphas.len()];
    buf[0] = E::one();
    let mut size = 1usize;
    for &a in alphas.iter().rev() {
        let one_minus_a = E::one() - a;
        for i in (0..size).rev() {
            let v = buf[i];
            buf[2 * i] = v * one_minus_a;
            buf[2 * i + 1] = v * a;
        }
        size *= 2;
    }
    buf.truncate(width);
    buf
}

impl<F, E, H> CanonicalPcs<F, H> for Parameters<F, E>
where
    F: NTTField + Serialize,
    E: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    type State = State<F, E, H>;
    type BatchProof = Proof<F, E, H::Output>;
    type SingleProof = Proof<F, E, H::Output>;
    type MultiRootProof = MultiRootProof<F, E, H::Output>;
    const LINEAR_DOMAIN: &'static [u8] = b"whir packed canonical linear relations v1";
    const ACCUMULATOR_DOMAIN: &'static [u8] = b"whir packed accumulator canonical linkage v1";
    const NTT_DOMAIN: &'static [u8] = b"whir packed tensor NTT v1";
    const RELATION_DOMAIN: &'static [u8] = b"HasteBoots whir canonical packed relation v1";
    type Error = Error;
    const REGISTRY_DOMAIN: &'static [u8] = b"whir packed deferred opening registry v1";
    const CLAIM_DOMAIN: &'static [u8] = b"whir packed deferred opening claim v1";
    const SEAL_DOMAIN: &'static [u8] = b"whir packed deferred opening seal v1";

    fn num_vars(&self) -> usize {
        Parameters::num_vars(self)
    }

    fn width(&self) -> usize {
        Parameters::width(self)
    }

    fn zk_mask_params(&self) -> (usize, usize, usize) {
        let w = self.whir();
        (w.blowup, w.queries[0], w.pow_bits)
    }

    fn context(&self) -> Result<H::Output, Self::Error> {
        Ok(self.context_digest::<H>())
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
        Parameters::commit_with_rng::<H, R>(self, table, Some(rng))
    }

    fn commit_group<R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        rng: &mut R,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error> {
        Parameters::commit_group_with_rng::<H, R>(self, tables, Some(rng))
    }

    fn table(state: &Self::State) -> &PackedTable<F> {
        State::table(state)
    }

    fn open_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        state: &Self::State,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<Self::BatchProof, Self::Error> {
        Parameters::open_many::<H>(self, t, root, state, queries, values)
    }

    fn verify_many(
        &self,
        t: &mut Transcript<F>,
        root: &Commitment<H::Output>,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
        proof: &Self::BatchProof,
    ) -> Result<(), Self::Error> {
        Parameters::verify_many::<H>(self, t, root, queries, values, proof)
    }

    fn open_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        Parameters::open_multi_root::<H>(self, t, roots, states, queries, values_per_root)
    }

    fn verify_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        queries: &[Vec<MatrixPair<F>>],
        values_per_root: &[Vec<Vec<F>>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        Parameters::verify_multi_root::<H>(self, t, roots, queries, values_per_root, proof)
    }

    fn lift_logical_rows(&self) -> Option<usize> {
        match &self.inner {
            InnerParams::Plain(_) => None,
            InnerParams::Lifted(lp) => Some(lp.num_rows),
        }
    }

    fn lift_row_len(&self) -> Option<usize> {
        match &self.inner {
            InnerParams::Plain(_) => None,
            InnerParams::Lifted(lp) => Some(1usize << lp.inner.num_vars),
        }
    }

    fn has_batchfold(&self) -> bool {
        self.batchfold.is_some() && (!self.zk_blinding || matches!(self.inner, InnerParams::Lifted(_)))
    }

    fn commit_lift_evals_suspended<R: Rng + CryptoRng>(
        &self,
        evals_per_table: Vec<Vec<F>>,
        rng: &mut R,
    ) -> Option<Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error>> {
        let InnerParams::Lifted(lp) = &self.inner else {
            return None;
        };
        if (1usize << self.lane_vars) != self.width {
            return None;
        }
        let prepared: Vec<(PackedTable<F>, Vec<F>)> = evals_per_table
            .into_iter()
            .map(|evals| {
                let empty = PackedTable::new(0, 1, vec![F::zero()])
                    .expect("empty placeholder table");
                (empty, evals)
            })
            .collect();
        let res = whir::lift_commit_group_retaining_ex::<F, E, H, R, _>(
            lp,
            prepared,
            Some(rng),
            false,
        )
        .map(|(whir_comms, retained)| {
            let context = self.context_digest::<H>();
            let comms = whir_comms
                .into_iter()
                .map(|c| Commitment { root: c.root })
                .collect();
            let states = retained
                .into_iter()
                .map(|retained| wrap_lift_slot::<F, E, H>(retained, context))
                .collect();
            (comms, states)
        });
        Some(res)
    }

    fn restore_lift_evals(&self, states: &mut [Self::State], evals_per_table: Vec<Vec<F>>) {
        for (s, evals) in states.iter_mut().zip(evals_per_table.into_iter()) {
            if let InnerState::Lifted(st) = &mut s.inner {
                st.evals = evals;
                st.evals_u8.clear();
            }
        }
    }

    fn commit_lift_compact_suspended<R: Rng + CryptoRng>(
        &self,
        sources: &[whir::LiftCompactRowRef<'_, F>],
        rng: &mut R,
    ) -> Option<Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error>> {
        let InnerParams::Lifted(lp) = &self.inner else {
            return None;
        };
        if (1usize << self.lane_vars) != self.width {
            return None;
        }
        let owners: Vec<PackedTable<F>> = (0..sources.len())
            .map(|_| PackedTable::new(0, 1, vec![F::zero()]).expect("empty placeholder table"))
            .collect();
        let res = whir::lift_commit_group_compact_suspended::<F, E, H, R, _>(
            lp,
            owners,
            sources,
            Some(rng),
        )
        .map(|(whir_comms, retained)| {
            let context = self.context_digest::<H>();
            let comms = whir_comms
                .into_iter()
                .map(|c| Commitment { root: c.root })
                .collect();
            let states = retained
                .into_iter()
                .map(|retained| wrap_lift_slot::<F, E, H>(retained, context))
                .collect();
            (comms, states)
        });
        Some(res)
    }

    fn restore_lift_evals_compact(
        &self,
        states: &mut [Self::State],
        sources: Vec<whir::LiftCompactRestore<F>>,
    ) {
        for (s, src) in states.iter_mut().zip(sources.into_iter()) {
            if let InnerState::Lifted(st) = &mut s.inner {
                match src {
                    whir::LiftCompactRestore::Field(evals) => {
                        st.evals = evals;
                        st.evals_u8.clear();
                    }
                    whir::LiftCompactRestore::U8(bytes) => {
                        st.evals.clear();
                        st.evals_u8 = bytes;
                    }
                }
            }
        }
    }

    fn clone_with_extra_logical_vars(&self, extra_vars: usize) -> Option<Result<Self, Self::Error>> {
        Some(Parameters::with_extra_logical_vars(self, extra_vars))
    }

    fn is_zk_blinding(&self) -> bool {
        self.zk_blinding
    }

    fn drop_states(states: Vec<Self::State>) {
        use rayon::prelude::*;
        states.into_par_iter().for_each(drop);
    }

    fn suspend_lift_evals(&self, states: &mut [Self::State]) {
        if self.batchfold.is_some()
            && !self.zk_blinding
            && matches!(self.inner, InnerParams::Lifted(_))
        {
            let total_bytes: usize = states
                .iter()
                .map(|s| match &s.inner {
                    InnerState::Lifted(st) => st.evals.len().saturating_mul(std::mem::size_of::<F>()),
                    InnerState::Plain(_) => 0,
                })
                .sum();
            if total_bytes >= 2 * 1024 * 1024 * 1024 {
                use rayon::prelude::*;
                states.par_iter_mut().for_each(|s| {
                    if let InnerState::Lifted(st) = &mut s.inner {
                        st.evals = Vec::new();
                    }
                });
            }
        }
    }

    fn release_tables_for_batchfold_open(
        &self,
        states: &mut [Self::State],
        layouts: Option<&[whir::LiftRowLayout]>,
    ) {
        if self.batchfold.is_some()
            && !self.zk_blinding
        {
            if let InnerParams::Lifted(lp) = &self.inner {
                let any_suspended = states.iter().any(|s| match &s.inner {
                    InnerState::Lifted(st) => st.evals.is_empty(),
                    InnerState::Plain(_) => false,
                });
                if any_suspended {
                    if let Some(layouts) = layouts {
                        if layouts.len() == states.len() {
                            let row_len = 1usize << lp.inner.num_vars;
                            let padded_lanes = 1usize << self.lane_vars;
                            let cells = 1usize << self.logical_vars;
                            // Re-extract `evals` table-by-table and IMMEDIATELY drop each dense `table`
                            // so RAM drops monotonically from `38 GiB -> 14.5 GiB` (`+0.75 GiB` peak).
                            for (s, layout) in states.iter_mut().zip(layouts.iter()) {
                                if let InnerState::Lifted(st) = &mut s.inner {
                                    if st.evals.is_empty() {
                                        let table = std::mem::replace(
                                            &mut s.table,
                                            PackedTable::new(0, 1, vec![F::zero()])
                                                .expect("empty placeholder table"),
                                        );
                                        if let Ok((_, evals)) = prepare_lift_input(
                                            table,
                                            layout,
                                            cells,
                                            padded_lanes,
                                            row_len,
                                            &lift_zero_row,
                                            &lift_equal_rows,
                                        ) {
                                            st.evals = evals;
                                        }
                                    } else if let Ok(empty) = PackedTable::new(0, 1, vec![F::zero()]) {
                                        s.table = empty;
                                    }
                                }
                            }
                            return;
                        }
                    }
                }
                use rayon::prelude::*;
                states.par_iter_mut().for_each(|s| {
                    if let Ok(empty) = PackedTable::new(0, 1, vec![F::zero()]) {
                        s.table = empty;
                    }
                });
            }
        }
    }

    fn commit_group_with_layouts<R: Rng + CryptoRng>(
        &self,
        tables: &[PackedTable<F>],
        layouts: &[whir::LiftRowLayout],
        rng: &mut R,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error> {
        Parameters::commit_group_with_layouts_rng::<H, R>(self, tables, layouts, Some(rng))
    }

    fn commit_group_with_layouts_owned<R: Rng + CryptoRng>(
        &self,
        tables: Vec<PackedTable<F>>,
        layouts: &[whir::LiftRowLayout],
        rng: &mut R,
    ) -> Result<(Vec<Commitment<H::Output>>, Vec<Self::State>), Self::Error> {
        Parameters::commit_group_with_layouts_owned_rng::<H, R>(self, tables, layouts, Some(rng))
    }

    fn open_deferred_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        stages: &[DeferredStageClaim<F>],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        Parameters::open_deferred_multi_root::<H>(self, t, roots, states, stages)
    }

    fn open_deferred_multi_root_with_layouts(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        stages: &[DeferredStageClaim<F>],
        layouts: &[whir::LiftRowLayout],
    ) -> Result<Self::MultiRootProof, Self::Error> {
        Parameters::open_deferred_multi_root_with_layouts::<H>(
            self, t, roots, states, stages, layouts,
        )
    }

    fn verify_deferred_multi_root(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        stages: &[DeferredStageClaim<F>],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        Parameters::verify_deferred_multi_root::<H>(self, t, roots, stages, proof)
    }

    fn verify_deferred_multi_root_with_layouts(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        stages: &[DeferredStageClaim<F>],
        layouts: &[whir::LiftRowLayout],
        proof: &Self::MultiRootProof,
    ) -> Result<(), Self::Error> {
        Parameters::verify_deferred_multi_root_with_layouts::<H>(
            self, t, roots, stages, layouts, proof,
        )
    }

    fn open_deferred_multi_root_blinded(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        states: &[&Self::State],
        real_stages: &[DeferredStageClaim<F>],
        masked_stages: &[DeferredStageClaim<F>],
        stage_value_otp_offsets: &[Vec<Vec<usize>>],
        stage_value_otps: &[Vec<Vec<Vec<F>>>],
        layouts: Option<&[whir::LiftRowLayout]>,
        alloc_otp: &mut dyn FnMut(usize) -> Result<(usize, Vec<F>), String>,
    ) -> Result<(Self::MultiRootProof, Vec<BlindedLinearCheck<F>>), Self::Error> {
        Parameters::open_deferred_multi_root_blinded_inner::<H>(
            self,
            t,
            roots,
            states,
            real_stages,
            masked_stages,
            stage_value_otp_offsets,
            stage_value_otps,
            layouts,
            alloc_otp,
        )
    }

    fn verify_deferred_multi_root_blinded(
        &self,
        t: &mut Transcript<F>,
        roots: &[&Commitment<H::Output>],
        masked_stages: &[DeferredStageClaim<F>],
        stage_value_otp_offsets: &[Vec<Vec<usize>>],
        layouts: Option<&[whir::LiftRowLayout]>,
        proof: &Self::MultiRootProof,
        alloc_otp_offset: &mut dyn FnMut(usize) -> Result<usize, String>,
    ) -> Result<Vec<BlindedLinearCheck<F>>, Self::Error> {
        Parameters::verify_deferred_multi_root_blinded_inner::<H>(
            self,
            t,
            roots,
            masked_stages,
            stage_value_otp_offsets,
            layouts,
            proof,
            alloc_otp_offset,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks, GoldilocksExtension3};
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::Sha512;

    type F = Goldilocks;
    type E = GoldilocksExtension3;

    fn random_pair(width: usize, seed: u64) -> MatrixPair<F> {
        let mut vals0 = Vec::with_capacity(width * width);
        let mut vals1 = Vec::with_capacity(width * width);
        for i in 0..width * width {
            vals0.push(F::new((seed * 131 + i as u64 * 17 + 5) % 997));
            vals1.push(F::new((seed * 257 + i as u64 * 29 + 11) % 1009));
        }
        MatrixPair {
            zero: Matrix::new(width, vals0).unwrap(),
            one: Matrix::new(width, vals1).unwrap(),
        }
    }

    #[test]
    fn plain_group_suffixes_and_leaf_bytes_follow_table_order() {
        use rand::RngCore;

        let params = Parameters::<F, E>::new(5, 2, 4, 8)
            .unwrap()
            .with_zk_blinding(true)
            .unwrap();
        let InnerParams::Plain(p) = &params.inner else {
            panic!("expected plain WHIR");
        };
        let tables: Vec<_> = (0..3)
            .map(|i| PackedTable::new(5, 2, vec![F::new(13 + i); 64]).unwrap())
            .collect();
        let mut rng = StdRng::seed_from_u64(103);
        let mut reference = rng.clone();
        let (_, states) = params
            .commit_group_with_rng::<Sha512, _>(&tables, Some(&mut rng))
            .unwrap();
        assert_eq!(states.len(), tables.len());
        let rows: Vec<_> = states
            .iter()
            .map(|s| match &s.inner {
                InnerState::Plain(row) => row,
                _ => panic!("expected plain row"),
            })
            .collect();
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(row.group_index as usize, i);
            assert_eq!(row.group_size as usize, rows.len());
            assert!(std::sync::Arc::ptr_eq(&rows[0].tree, &row.tree));
            assert_eq!(&row.evals[..64], tables[i].values());
            assert_eq!(row.evals.len(), 1 << p.num_vars);
            let mut seed = [0u8; 32];
            reference.fill_bytes(&mut seed);
            let mut sampler = StdRng::from_seed(seed);
            for x in &row.evals[64..] {
                assert_eq!(*x, F::random(&mut sampler));
            }
        }
        assert_eq!(rng.next_u64(), reference.next_u64());
        let block = 1 << p.folding_factors[0];
        let leaves = rows[0].codeword.len() / block;
        assert!(leaves >= 8 && leaves % 8 == 0);
        for i in 0..leaves {
            let mut frame = b"WHG1".to_vec();
            frame.extend_from_slice(p.context::<Sha512>().as_ref());
            frame.extend_from_slice(&(i as u64).to_le_bytes());
            frame.extend_from_slice(&((rows.len() * block) as u64).to_le_bytes());
            for row in &rows {
                for x in &row.codeword[i * block..(i + 1) * block] {
                    frame.extend_from_slice(&x.value().to_le_bytes());
                }
            }
            let mut h = Sha512::new();
            h.update_hash_value(&frame);
            assert_eq!(rows[0].tree.tree[i], h.output_reset());
        }
    }

    #[test]
    fn lift_budget_matches_wide_arithmetic() {
        let cap = 1u64 << 48;
        for r in [1, 2, 186, cap / 4, cap / 4 + 1, cap, cap + 1] {
            for q in [1, 2, 106, 227, 1 << 20] {
                for w in [1, 3, 4, 5, 8, 1 << 20] {
                    for s in [1, 2, 5, 64, cap + 2] {
                        let cost = r as u128 * (q as u128 * w as u128 - 1 + (s - 1) as u128);
                        assert_eq!(lift_stage_fits(r, q, w, s), cost <= cap as u128);
                    }
                }
            }
        }
        assert!(!lift_stage_fits(0, 1, 1, 1));
        assert!(!lift_stage_fits(1, 0, 1, 1));
        assert!(!lift_stage_fits(1, 1, 0, 1));
        assert!(!lift_stage_fits(1, 1, 1, 0));
        assert!(!lift_stage_fits(1, u64::MAX, u64::MAX, 1));
        assert!(!lift_stage_fits(u64::MAX, 1, 4, u64::MAX));
    }

    #[test]
    fn lift_otp_blocks_follow_claim_and_missing_order() {
        let layouts = [2, 3, 5].map(LiftRowLayout::dense);
        let stages: [&[usize]; 3] = [&[2, 0], &[1], &[2, 1]];
        let queries = [vec![(); 2], vec![(); 1], vec![(); 3]];
        let positions = stages.map(|ts| stage_positions(ts, layouts.len()).unwrap());
        let rows = otp_row_blocks(&stages, |ts| *ts, &queries, &layouts, 4).unwrap();
        assert_eq!(
            rows,
            [vec![(2, 20), (2, 8)], vec![(1, 12)], vec![(3, 20), (3, 12)]]
        );
        let cross = otp_cross_blocks(&positions, &layouts, 4).unwrap();
        assert_eq!(cross, [(2, 4), (2, 4), (3, 4), (5, 4)]);
        assert!(otp_row_blocks(&stages, |ts| *ts, &queries[1..], &layouts, 4).is_none());
        assert!(otp_row_blocks(&stages, |ts| *ts, &queries, &layouts[..2], 4).is_none());
        assert!(otp_row_blocks(&stages, |ts| *ts, &queries, &layouts, usize::MAX).is_none());
        assert!(otp_cross_blocks(&[vec![None]], &layouts, 4).is_none());
        assert_eq!(otp_cross_blocks(&[], &layouts, 4), Some(vec![]));
    }

    #[test]
    fn lift_otp_offsets_preserve_order_and_stop_on_error() {
        let rows = [vec![(2, 8), (2, 12)], vec![(1, 16)]];
        let crosses = [(3, 4), (1, 4)];
        let expected = [8, 8, 12, 12, 16, 4, 4, 4, 4, 4];
        for reject in 0..=expected.len() {
            let mut calls = Vec::new();
            let mut cursor = 7;
            let result = lift_otp_offsets(&rows, &crosses, 4, &mut |len| {
                let i = calls.len();
                calls.push(len);
                if i == reject {
                    return Err(i);
                }
                let off = cursor;
                cursor += len;
                Ok(off)
            });
            assert_eq!(calls, expected[..(reject + 1).min(expected.len())]);
            assert_eq!(cursor, 7 + expected[..reject].iter().sum::<usize>());
            if reject < expected.len() {
                assert_eq!(result, Err(reject));
            } else {
                let (stage, cross, mask) = result.unwrap();
                assert_eq!(stage, [vec![vec![7, 15], vec![23, 35]], vec![vec![47]]]);
                assert_eq!(cross, [vec![63, 67, 71], vec![75]]);
                assert_eq!(mask, 79);
            }
        }
    }

    #[test]
    fn checked_lift_offsets_validate_before_reserving() {
        let layouts = [2, 1].map(LiftRowLayout::dense);
        let queries = [vec![(); 2]];
        let positions = [vec![Some(0), None]];
        let rows = [vec![vec![vec![0; 8]; 2]]];
        let crosses = [vec![0]];
        let truncated = [vec![Some(0)]];
        for (index, slots, expected) in [
            (2, &positions[..], LiftOffsetError::RowBlocks),
            (0, &truncated[..], LiftOffsetError::CrossBlocks),
            (0, &[][..], LiftOffsetError::Cross),
        ] {
            let result = checked_lift_offsets(
                &[vec![index]],
                |s| s,
                &queries,
                slots,
                &layouts,
                4,
                4,
                &rows,
                &crosses,
                &mut |_| -> Result<usize, ()> { panic!("invalid plan reached allocator") },
            );
            assert_eq!(result, Err(expected));
        }
        let lengths = [8, 8, 4, 4];
        for reject in 0..=lengths.len() {
            let mut calls = Vec::new();
            let mut cursor = 5;
            let result = checked_lift_offsets(
                &[vec![0]],
                |s| s,
                &queries,
                &positions,
                &layouts,
                4,
                4,
                &rows,
                &crosses,
                &mut |len| {
                    calls.push(len);
                    if calls.len() == reject + 1 {
                        return Err(());
                    }
                    let off = cursor;
                    cursor += len;
                    Ok(off)
                },
            );
            assert_eq!(calls, lengths[..(reject + 1).min(lengths.len())]);
            assert_eq!(cursor, 5 + lengths[..reject].iter().sum::<usize>());
            if reject < lengths.len() {
                assert_eq!(result, Err(LiftOffsetError::Allocation));
            } else {
                assert_eq!(
                    result.unwrap(),
                    (vec![vec![vec![5, 13]]], vec![vec![21]], 25)
                );
            }
        }
    }

    #[test]
    fn blinded_lift_shape_scans_match_nested_lengths() {
        use LiftRowMismatch::*;
        let blocks = vec![vec![(2, 4), (2, 8)], vec![(1, 0)]];
        let good = vec![
            vec![vec![vec![0; 4]; 2], vec![vec![0; 8]; 2]],
            vec![vec![vec![]]],
        ];
        assert_eq!(lift_row_mismatch(&good, &blocks), None);
        assert_eq!(lift_row_mismatch(&good[..1], &blocks), Some(Stages));
        assert_eq!(lift_row_mismatch(&good, &blocks[..1]), Some(Stages));
        for stage in 0..good.len() {
            let mut bad = good.clone();
            bad[stage].pop();
            assert_eq!(lift_row_mismatch(&bad, &blocks), Some(Tables));
            for table in 0..good[stage].len() {
                let mut bad = good.clone();
                bad[stage][table].push(vec![]);
                assert_eq!(lift_row_mismatch(&bad, &blocks), Some(Queries));
                for query in 0..good[stage][table].len() {
                    let mut bad = good.clone();
                    bad[stage][table][query].push(0);
                    assert_eq!(lift_row_mismatch(&bad, &blocks), Some(Cells));
                }
            }
        }
        let mut bad = good;
        bad[0][0][0].pop();
        bad[0][1].clear();
        bad[1].clear();
        assert_eq!(lift_row_mismatch(&bad, &blocks), Some(Cells));

        let crosses = vec![vec![0; 3], vec![], vec![0; 2]];
        let counts = [(3, 4), (0, 4), (2, 4)];
        assert!(lift_cross_fit(&crosses, &counts));
        assert!(!lift_cross_fit(&crosses, &counts[..2]));
        assert!(!lift_cross_fit(&crosses[..2], &counts));
        for i in 0..counts.len() {
            let mut bad = crosses.clone();
            bad[i].push(0);
            assert!(!lift_cross_fit(&bad, &counts));
        }
    }

    #[test]
    fn stage_positions_validate_and_invert_ordered_indices() {
        // Exhaust all lists up to length four including an out-of-range table.
        for tables in 0usize..=4 {
            for len in 0..=4 {
                for mut code in 0..(tables + 1).pow(len) {
                    let indices: Vec<_> = (0..len)
                        .map(|_| {
                            let table = code % (tables + 1);
                            code /= tables + 1;
                            table
                        })
                        .collect();
                    let valid = !indices.is_empty()
                        && indices
                            .iter()
                            .enumerate()
                            .all(|(i, &u)| u < tables && !indices[..i].contains(&u));
                    let expected = valid.then(|| {
                        (0..tables)
                            .map(|u| indices.iter().position(|&v| u == v))
                            .collect::<Vec<_>>()
                    });
                    assert_eq!(stage_positions(&indices, tables), expected);
                }
            }
        }
        assert_eq!(stage_positions(&[usize::MAX], 1), None);
    }

    #[test]
    fn canonical_queries_reduce_both_matrices_and_responses() {
        let params = Parameters::<F, E>::new(8, 4, 4, 24).unwrap();
        let prime = F::MODULUS_VALUE;
        let lazy = [prime, prime + 1, u64::MAX, prime - 1];
        let raw: Vec<_> = lazy.iter().copied().map(F::new).collect();
        let pair = MatrixPair {
            zero: Matrix::new(4, raw.repeat(4)).unwrap(),
            one: Matrix::new(4, raw.iter().copied().rev().collect::<Vec<_>>().repeat(4)).unwrap(),
        };
        let (queries, values) = params
            .canonical_claims(&[vec![pair.clone(); 8]], std::slice::from_ref(&raw))
            .unwrap();
        let check = |xs: &[F], expected: &[u64]| {
            assert_eq!(xs.len(), expected.len());
            for (x, word) in xs.iter().zip(expected) {
                assert!(x.is_canonical());
                assert_eq!(x.value(), word % prime);
            }
        };
        check(&values[0], &lazy);
        for p in &queries[0] {
            check(p.zero.values(), &lazy.repeat(4));
            let mut rev = lazy;
            rev.reverse();
            check(p.one.values(), &rev.repeat(4));
        }
        assert!(pair.canonical_pair(0).is_none());
        assert!(pair.canonical_pair(usize::MAX).is_none());
        let mut mixed = pair;
        mixed.one = Matrix::identity(3).unwrap();
        assert!(params.canonical_queries(&[vec![mixed; 8]]).is_err());
    }

    #[test]
    fn canonical_batches_preserve_order_and_stop_at_first_error() {
        let calls = std::cell::Cell::new(0);
        let result = map_queries(&[2, 3, 0, 4], |x| {
            calls.set(calls.get() + 1);
            if *x == 0 { Err("zero") } else { Ok(*x) }
        });
        assert_eq!(result, Err("zero"));
        assert_eq!(calls.get(), 3);

        let params = Parameters::<F, E>::new(8, 4, 4, 24).unwrap();
        let query = |seed: u64| {
            (0u64..8)
                .map(|i| random_pair(4, seed + i))
                .collect::<Vec<_>>()
        };
        let stage = |queries| DeferredStageClaim {
            table_indices: vec![1, 0],
            queries,
            values_per_table: vec![],
            ntt_poly_size: None,
        };
        let mut stages = [
            stage(vec![query(1), query(2), query(1)]),
            stage(vec![query(3)]),
        ];
        let canonical = params.canonical_stage_queries(&stages).unwrap();
        assert_eq!(canonical[0], stages[0].queries);
        assert_eq!(canonical[1], stages[1].queries);
        stages[1].queries[0].pop();
        assert!(params.canonical_stage_queries(&stages).is_err());
        assert!(params.canonical_queries(&[]).is_err());
        assert!(params.canonical_values(2, &[vec![F::new(0); 4]]).is_err());
        assert!(params.canonical_values(1, &[vec![F::new(0); 3]]).is_err());
    }

    #[test]
    fn lift_physical_total_detects_overflow() {
        let mut layouts = [whir::LiftRowLayout::dense(2), whir::LiftRowLayout::dense(3)];
        assert_eq!(lift_row_total(&[]), Some(0));
        assert_eq!(lift_row_total(&layouts), Some(5));
        layouts[1].phys_rows = usize::MAX - 2;
        assert_eq!(lift_row_total(&layouts), Some(usize::MAX));
        layouts[1].phys_rows += 1;
        assert_eq!(lift_row_total(&layouts), None);
        assert_eq!(dense_row_total(usize::MAX, 1), Some(usize::MAX));
        assert_eq!(dense_row_total(usize::MAX, 2), None);
    }

    #[test]
    fn lift_stage_scan_checks_each_query_vector() {
        let mut queries = vec![vec![(); 1], vec![(); 3], vec![(); 2]];
        assert!(lift_stages_fit(186, &queries, 4));
        for i in 0..queries.len() {
            let saved = std::mem::take(&mut queries[i]);
            assert!(!lift_stages_fit(186, &queries, 4));
            queries[i] = saved;
        }
        assert!(deferred_lift_layouts::<()>(None, 2, 2, &[], 4).is_err());
    }

    #[test]
    fn padded_rows_preserve_lanes_and_first_occurrences() {
        use num_traits::Zero;
        let layout = LiftRowLayout::new(2, vec![Some(1), None, Some(0), Some(1)]).unwrap();
        let reps = first_lift_rows(&layout);
        for width in [1, 3, 4, 5, 7, 8] {
            let cells = 3;
            let lanes = 8;
            let physical: Vec<F> = (1..=2 * cells * width).map(F::from).collect();
            let full = layout.expand_row_evals(&physical, cells * width).unwrap();
            let padded = lift_pad_cells(&full, 4 * cells, width, lanes, F::zero()).unwrap();
            let packed = layout
                .extract_physical_rows(&padded, cells * lanes)
                .unwrap();
            for p in 0..2 {
                let src = lift_source_row(&full, &reps, p, cells, width);
                for cell in 0..cells {
                    let base = (p * cells + cell) * lanes;
                    assert_eq!(
                        &packed[base..base + width],
                        &src[cell * width..(cell + 1) * width]
                    );
                    assert!(packed[base + width..base + lanes]
                        .iter()
                        .all(|v| v.is_zero()));
                }
            }
        }
        assert!(lift_pad_cells(&[1], 1, 2, 1, 0).is_none());
        assert!(lift_pad_cells(&[1], 2, 1, 2, 0).is_none());
        assert!(lift_pad_cells(&[], usize::MAX, 1, 2, 0).is_none());
    }

    #[test]
    fn lift_map_validation_matches_range_and_coverage() {
        for len in 0..=4 {
            for code in 0..6usize.pow(len) {
                let map: Vec<_> = (0..len)
                    .map(|i| (code / 6usize.pow(i) % 6).checked_sub(1))
                    .collect();
                for n in 0..=5 {
                    let valid = n > 0
                        && map.iter().flatten().all(|&p| p < n)
                        && (0..n).all(|p| map.contains(&Some(p)));
                    let layouts = [
                        LiftRowLayout::dense(1),
                        LiftRowLayout {
                            phys_rows: n,
                            row_map: map.clone(),
                        },
                    ];
                    assert_eq!(LiftRowLayout::new(n, map.clone()).is_ok(), valid);
                    assert_eq!(whir::lift_maps_issue(&layouts).is_none(), valid);
                    if valid {
                        let first = first_lift_rows(&layouts[1]);
                        assert_eq!(first.len(), n);
                        let words: Vec<_> = (0..map.len() * 6).collect();
                        for p in 0..n {
                            let i = map.iter().position(|&entry| entry == Some(p)).unwrap();
                            assert_eq!(first[p], i);
                            assert_eq!(
                                lift_source_row(&words, &first, p, 2, 3),
                                &words[i * 6..(i + 1) * 6]
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn deferred_layout_bytes_match_owned_layouts() {
        let stages = [vec![()]];
        let dense = vec![LiftRowLayout::dense(3); 2];
        let mut custom = dense.clone();
        custom[1] = LiftRowLayout::new(1, vec![Some(0), None, Some(0)]).unwrap();
        for (input, expected) in [(None, &dense), (Some(custom.as_slice()), &custom)] {
            let layouts = deferred_lift_layouts(input, 2, 3, &stages, 4).unwrap();
            let config = bincode::config::standard();
            assert_eq!(
                bincode::serde::encode_to_vec(&layouts, config).unwrap(),
                bincode::serde::encode_to_vec(expected, config).unwrap()
            );
        }
        assert!(deferred_lift_layouts(Some(&custom), 1, 3, &stages, 4).is_err());
        custom[1].row_map.pop();
        assert!(deferred_lift_layouts(Some(&custom), 2, 3, &stages, 4).is_err());
    }

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn deferred_physical_row_limit() {
        let stages = [vec![()]];
        let limit = 1usize << 39;
        // Exercise admission without materializing enormous dense layouts.
        assert!(check_lift_layouts(None, 2, limit / 2, &stages, 4).is_ok());
        assert!(matches!(
            check_lift_layouts(None, 1, limit + 1, &stages, 4),
            Err(LiftLayoutError::Budget)
        ));
        assert!(matches!(
            check_lift_layouts(None, 2, limit, &stages, 4),
            Err(LiftLayoutError::Budget)
        ));
    }

    #[test]
    fn lift_budget_uses_physical_rows_and_checks_every_stage() {
        let stages = [vec![()], vec![(); 2]];
        let mut layout = whir::LiftRowLayout::new(1, vec![Some(0), Some(0)]).unwrap();
        let check = |l: &whir::LiftRowLayout| {
            deferred_lift_layouts(Some(std::slice::from_ref(l)), 1, 2, &stages, 4)
                .map(|ls| matches!(ls, std::borrow::Cow::Borrowed(xs) if std::ptr::eq(&xs[0], l)))
        };
        assert!(check(&layout).unwrap());
        layout.row_map[1] = Some(1);
        assert!(check(&layout).is_err());
        layout.phys_rows = 2;
        layout.row_map[1] = Some(0);
        assert!(check(&layout).is_err());
        assert!(deferred_lift_layouts(None, usize::MAX, 2, &stages, 4).is_err());
        #[cfg(target_pointer_width = "64")]
        {
            let width = 1usize << 47;
            let sparse = whir::LiftRowLayout::new(1, vec![Some(0), None]).unwrap();
            assert!(deferred_lift_layouts(Some(&[sparse]), 1, 2, &stages, width).is_ok());
            assert!(deferred_lift_layouts(None, 1, 2, &stages, width).is_err());
        }
    }

    #[test]
    fn matrix_weighted_whir_single_and_batch_openings() {
        for &(num_vars, width) in &[(8usize, 4usize), (9usize, 3usize), (12usize, 4usize)] {
            let params = Parameters::<F, E>::new(num_vars, width, 4, 24).expect("params");
            let values: Vec<F> = (0..(1usize << num_vars) * width)
                .map(|i| F::new((i as u64 * 23 + 9) % 1013))
                .collect();
            let table = PackedTable::new(num_vars, width, values).unwrap();
            let mut rng = StdRng::seed_from_u64(42);
            let (comm, state) =
                <Parameters<F, E> as CanonicalPcs<F, Sha512>>::commit(&params, &table, &mut rng)
                    .expect("commit");

            let q1: Vec<MatrixPair<F>> = (0..num_vars)
                .map(|j| random_pair(width, 100 + j as u64))
                .collect();
            let q2: Vec<MatrixPair<F>> = (0..num_vars)
                .map(|j| random_pair(width, 200 + j as u64))
                .collect();
            let v1 = table.evaluate(&q1).unwrap();
            let v2 = table.evaluate(&q2).unwrap();

            // Single opening
            let mut pt = Transcript::<F>::new_classical(&[7u8; 64]);
            let proof = <Parameters<F, E> as CanonicalPcs<F, Sha512>>::open(
                &params, &mut pt, &comm, &state, &q1, &v1,
            )
            .expect("open");
            let mut vt = Transcript::<F>::new_classical(&[7u8; 64]);
            <Parameters<F, E> as CanonicalPcs<F, Sha512>>::verify(
                &params, &mut vt, &comm, &q1, &v1, &proof,
            )
            .expect("verify single");

            // Batch opening (Construction 5.5)
            let queries = vec![q1.clone(), q2.clone()];
            let evals = vec![v1.clone(), v2.clone()];
            let mut bpt = Transcript::<F>::new_classical(&[9u8; 64]);
            let bproof = <Parameters<F, E> as CanonicalPcs<F, Sha512>>::open_many(
                &params, &mut bpt, &comm, &state, &queries, &evals,
            )
            .expect("open_many");
            let mut bvt = Transcript::<F>::new_classical(&[9u8; 64]);
            <Parameters<F, E> as CanonicalPcs<F, Sha512>>::verify_many(
                &params, &mut bvt, &comm, &queries, &evals, &bproof,
            )
            .expect("verify_many");

            // Tampered value must reject
            let mut bad_evals = evals.clone();
            bad_evals[1][0] += F::new(1);
            let mut bvt_bad = Transcript::<F>::new_classical(&[9u8; 64]);
            assert!(
                <Parameters<F, E> as CanonicalPcs<F, Sha512>>::verify_many(
                    &params, &mut bvt_bad, &comm, &queries, &bad_evals, &bproof,
                )
                .is_err()
            );
        }
    }

    #[test]
    fn retained_lift_inputs_keep_table_and_physical_words_together() {
        for width in [3, 4] {
            let vars = 12;
            let params = Parameters::<F, E>::new(vars, width, 4, 24)
                .unwrap()
                .with_zk_blinding(true)
                .unwrap();
            let InnerParams::Lifted(lp) = &params.inner else {
                panic!("expected lifted parameters");
            };
            let cells = (1usize << vars) / lp.num_rows;
            let lanes = 1usize << params.lane_vars;
            let layouts = [
                LiftRowLayout::new(
                    2,
                    vec![Some(1), None, Some(0), Some(1), None, Some(0), None, None],
                )
                .unwrap(),
                LiftRowLayout::dense(lp.num_rows),
            ];
            let mut tables = Vec::new();
            let mut physical = Vec::new();
            for (t, layout) in layouts.iter().enumerate() {
                let words: Vec<_> = (0..layout.phys_rows * cells * width)
                    .map(|i| F::from(1 + t * 50000 + i))
                    .collect();
                let logical = layout.expand_row_evals(&words, cells * width).unwrap();
                tables.push(PackedTable::new(vars, width, logical).unwrap());
                let mut padded = vec![F::new(0); layout.phys_rows * cells * lanes];
                for (src, dst) in words
                    .chunks_exact(width)
                    .zip(padded.chunks_exact_mut(lanes))
                {
                    dst[..width].copy_from_slice(src);
                }
                physical.push(padded);
            }
            // An inconsistent cell count must also fail on the direct path.
            for count in [(1 << vars) - 1, usize::MAX] {
                assert!(matches!(
                    prepare_lift_input(
                        tables[0].clone(),
                        &layouts[0],
                        count,
                        lanes,
                        cells * lanes,
                        &lift_zero_row,
                        &lift_equal_rows,
                    ),
                    Err(LiftExtractError::Length)
                ));
            }
            for count in [1, 2] {
                let mut rng = StdRng::seed_from_u64(103);
                let (expected, _) = whir::lift_commit_group_with_rng::<F, E, Sha512, _>(
                    lp,
                    physical[..count].to_vec(),
                    Some(&mut rng),
                )
                .unwrap();
                let mut rng = StdRng::seed_from_u64(103);
                let borrowed = params
                    .commit_group_with_layouts_rng::<Sha512, _>(
                        &tables[..count],
                        &layouts[..count],
                        Some(&mut rng),
                    )
                    .unwrap();
                let owned_tables = tables[..count].to_vec();
                let allocations: Vec<_> =
                    owned_tables.iter().map(|t| t.values().as_ptr()).collect();
                let mut rng = StdRng::seed_from_u64(103);
                let owned = params
                    .commit_group_with_layouts_owned_rng::<Sha512, _>(
                        owned_tables,
                        &layouts[..count],
                        Some(&mut rng),
                    )
                    .unwrap();
                for i in 0..count {
                    assert_eq!(owned.1[i].table().values().as_ptr(), allocations[i]);
                }
                for (roots, states) in [borrowed, owned] {
                    assert_eq!(roots.len(), count);
                    assert_eq!(states.len(), count);
                    for i in 0..count {
                        assert_eq!(roots[i].root, expected[i].root);
                        assert_eq!(states[i].table().values(), tables[i].values());
                        let InnerState::Lifted(state) = &states[i].inner else {
                            panic!("expected lifted state");
                        };
                        assert_eq!(state.group_index as usize, i);
                        assert_eq!(state.phys_rows, layouts[i].phys_rows);
                        assert_eq!(state.evals, physical[i]);
                        assert_eq!(state.bound_root, expected[i].root);
                    }
                }
            }
        }
    }

    #[test]
    fn deferred_lifted_zk_and_batch_tail_eval_tamper_checks() {
        let num_vars = 12usize;
        let width = 4usize;
        let params = Parameters::<F, E>::new(num_vars, width, 4, 24)
            .expect("lifted params")
            .with_zk_blinding(true)
            .expect("zk blinding");
        let mut tables = Vec::new();
        for t in 0..3usize {
            let values: Vec<F> = (0..(1usize << num_vars) * width)
                .map(|i| F::new(((t + 1) as u64 * 37 + i as u64 * 19 + 3) % 1009))
                .collect();
            tables.push(PackedTable::new(num_vars, width, values).unwrap());
        }
        let mut rng = StdRng::seed_from_u64(777);
        let (mut comms, mut states) =
            <Parameters<F, E> as CanonicalPcs<F, Sha512>>::commit_group(&params, &tables[..2], &mut rng)
                .expect("commit group");
        let (c2, s2) =
            <Parameters<F, E> as CanonicalPcs<F, Sha512>>::commit(&params, &tables[2], &mut rng)
                .expect("commit single");
        comms.push(c2);
        states.push(s2);

        let q1: Vec<MatrixPair<F>> = (0..num_vars).map(|j| random_pair(width, 300 + j as u64)).collect();
        let q2: Vec<MatrixPair<F>> = (0..num_vars).map(|j| random_pair(width, 400 + j as u64)).collect();
        let stages = vec![
            DeferredStageClaim {
                table_indices: vec![0, 2],
                queries: vec![q1.clone()],
                values_per_table: vec![
                    vec![tables[0].evaluate(&q1).unwrap()],
                    vec![tables[2].evaluate(&q1).unwrap()],
                ],
                ntt_poly_size: None,
            },
            DeferredStageClaim {
                table_indices: vec![0, 1],
                queries: vec![q2.clone()],
                values_per_table: vec![
                    vec![tables[0].evaluate(&q2).unwrap()],
                    vec![tables[1].evaluate(&q2).unwrap()],
                ],
                ntt_poly_size: None,
            },
        ];
        let root_refs: Vec<&Commitment<<Sha512 as Hash>::Output>> = comms.iter().collect();
        let state_refs: Vec<&State<F, E, Sha512>> = states.iter().collect();

        for change_transform in [false, true] {
            let mut masked = stages.clone();
            if change_transform {
                masked[1].ntt_poly_size = Some(4);
            } else {
                masked[1].queries[0] = q1.clone();
            }
            let mut transcript = Transcript::<F>::new_classical(&[11u8; 64]);
            let result = params.open_deferred_multi_root_blinded_inner::<Sha512>(
                &mut transcript,
                &root_refs,
                &state_refs,
                &stages,
                &masked,
                &vec![vec![vec![0]; 2]; 2],
                &vec![vec![vec![vec![F::new(0); width]]; 2]; 2],
                None,
                &mut |_| panic!("mismatched queries must reject before allocating masks"),
            );
            assert!(matches!(
                result,
                Err(Error("blinded deferred stage query mismatch"))
            ));
        }
        // Exercise the actual blinded verifier with deterministic test masks.
        // Every malformed dimension must stop before the first allocator call.
        let offsets = vec![
            vec![vec![0], vec![width]],
            vec![vec![2 * width], vec![3 * width]],
        ];
        let mut end = 4 * width;
        let (blinded, prover_checks) = params
            .open_deferred_multi_root_blinded_inner::<Sha512>(
                &mut Transcript::<F>::new_classical(&[11u8; 64]),
                &root_refs,
                &state_refs,
                &stages,
                &stages,
                &offsets,
                &vec![vec![vec![vec![F::new(0); width]]; 2]; 2],
                None,
                &mut |n| {
                    let start = end;
                    end += n;
                    Ok((start, vec![F::new(0); n]))
                },
            )
            .expect("open OTP-blinded lift");
        let mut cursor = 4 * width;
        let verifier_checks = params
            .verify_deferred_multi_root_blinded_inner::<Sha512>(
                &mut Transcript::<F>::new_classical(&[11u8; 64]),
                &root_refs,
                &stages,
                &offsets,
                None,
                &blinded,
                &mut |n| {
                    let start = cursor;
                    cursor += n;
                    Ok(start)
                },
            )
            .expect("verify OTP-blinded lift");
        assert_eq!(cursor, end);
        assert_eq!(verifier_checks.len(), prover_checks.len());
        for (actual, expected) in verifier_checks.iter().zip(&prover_checks) {
            assert_eq!(actual.terms, expected.terms);
            assert_eq!(actual.rhs, expected.rhs);
        }
        for (case, expected) in [
            "blinded deferred lift row_evals stage count mismatch",
            "blinded deferred lift row_evals table count mismatch",
            "blinded deferred lift row_evals query count mismatch",
            "blinded deferred lift row_evals shape mismatch",
            "blinded deferred lift cross_evals shape mismatch",
            "blinded deferred lift cross_evals shape mismatch",
        ]
        .into_iter()
        .enumerate()
        {
            let mut malformed = blinded.clone();
            let MultiRootProof::DeferredLiftedBlinded(dl) = &mut malformed else {
                panic!("expected a lifted proof");
            };
            match case {
                0 => dl.masked_row_evals.clear(),
                1 => dl.masked_row_evals[1].clear(),
                2 => dl.masked_row_evals[1][1].clear(),
                3 => dl.masked_row_evals[1][1][0].clear(),
                4 => dl.masked_cross_evals.clear(),
                _ => dl.masked_cross_evals[1].clear(),
            }
            let result = params.verify_deferred_multi_root_blinded_inner::<Sha512>(
                &mut Transcript::<F>::new_classical(&[11u8; 64]),
                &root_refs,
                &stages,
                &offsets,
                None,
                &malformed,
                &mut |_| panic!("invalid shape reached OTP allocation"),
            );
            assert!(matches!(result, Err(Error(message)) if message == expected));
        }

        let mut pt = Transcript::<F>::new_classical(&[11u8; 64]);
        let proof = params
            .open_deferred_multi_root::<Sha512>(&mut pt, &root_refs, &state_refs, &stages)
            .expect("open deferred lifted zk");
        let mut vt = Transcript::<F>::new_classical(&[11u8; 64]);
        params
            .verify_deferred_multi_root::<Sha512>(&mut vt, &root_refs, &stages, &proof)
            .expect("verify deferred lifted zk");

        // 1. Tampering with cross_evals must reject.
        let mut bad_cross = proof.clone();
        if let MultiRootProof::DeferredLifted(ref mut inner) = bad_cross {
            inner.cross_evals[0][0] += E::from_base(F::new(1));
        }
        let mut vt_bad = Transcript::<F>::new_classical(&[11u8; 64]);
        assert!(params
            .verify_deferred_multi_root::<Sha512>(&mut vt_bad, &root_refs, &stages, &bad_cross)
            .is_err());

        // 2. Tampering with 2026-448 batch tail eval quotient must reject.
        let mut bad_tail_q = proof.clone();
        if let MultiRootProof::DeferredLifted(ref mut inner) = bad_tail_q {
            let zk = inner.lift_proof.zk_opening.as_mut().expect("zk opening present");
            zk.tail_batch_quotient[0] += E::from_base(F::new(1));
        }
        let mut vt_bad = Transcript::<F>::new_classical(&[11u8; 64]);
        assert!(params
            .verify_deferred_multi_root::<Sha512>(&mut vt_bad, &root_refs, &stages, &bad_tail_q)
            .is_err());

        // 3. Tampering with tail_evals must reject.
        let mut bad_tail_e = proof.clone();
        if let MultiRootProof::DeferredLifted(ref mut inner) = bad_tail_e {
            let zk = inner.lift_proof.zk_opening.as_mut().expect("zk opening present");
            zk.tail_evals[0] += E::from_base(F::new(1));
        }
        let mut vt_bad = Transcript::<F>::new_classical(&[11u8; 64]);
        assert!(params
            .verify_deferred_multi_root::<Sha512>(&mut vt_bad, &root_refs, &stages, &bad_tail_e)
            .is_err());
    }

    #[test]
    fn block_dots_match_direct_folds_and_virtual_ntt() {
        use algebra::transformation::AbstractNTT;
        assert!(use_block_dots(4, 1, 12, Some(1024)));
        assert!(!use_block_dots(4, 1, 12, Some(2048)));
        assert!(!use_block_dots(4, 2, 16, None));
        assert!(!use_block_dots(3, 1, 16, None));
        assert!(!use_block_dots(4, 1, 11, None));
        let vars = 12;
        let q: Vec<_> = (0..vars).map(|j| random_pair(4, j as u64 + 23)).collect();
        let row: Vec<_> = (0..(4usize << vars))
            .map(|j| F::new((j as u64).wrapping_mul(0x9e3779b97f4a7c15)))
            .collect();
        for size in [None, Some(256usize), Some(1024)] {
            let mut direct = row.clone();
            if let Some(n) = size {
                F::init_ntt_table(n.ilog2()).unwrap();
                let plan = F::get_ntt_table(n.ilog2()).unwrap();
                for poly in direct.chunks_exact_mut(n) {
                    plan.transform_slice(poly);
                }
            }
            let weights = block_query(&q, size).unwrap();
            let reduced = fold_block_dots(&row, &weights);
            let got = PackedTable::evaluate_slice(
                vars - BLOCK_VARS, 4, &reduced, &q[BLOCK_VARS..],
            ).unwrap();
            let expected = PackedTable::evaluate_slice(vars, 4, &direct, &q).unwrap();
            assert_eq!(got, expected, "poly size {size:?}");
        }
    }

    #[test]
    fn batched_weight_layout_preserves_rows_and_zeros_all_padding() {
        use algebra::GoldilocksExtension4 as E;
        use num_traits::{One, Zero};

        let gamma = E::from_base_fn(|d| F::new(37 + 17 * d as u64));
        for logical in [11usize, 12, 13] {
            for w in [3usize, 4] {
                let lanes = w.next_power_of_two();
                let params = Parameters::<F, E>::new(logical, w, 4, 32).unwrap();
                let query: Vec<_> = (0..logical).map(|i| random_pair(w, 51 + i as u64)).collect();
                let mut expected = vec![E::one(); w];
                for j in 1..w {
                    expected[j] = expected[j - 1] * gamma;
                }
                for pair in query.iter().rev() {
                    let mut next = Vec::with_capacity(2 * expected.len());
                    for row in expected.chunks_exact(w) {
                        for m in [&pair.zero, &pair.one] {
                            for j in 0..w {
                                next.push((0..w).fold(E::zero(), |sum, i| {
                                    sum + row[i] * m.values()[i * w + j]
                                }));
                            }
                        }
                    }
                    expected = next;
                }
                for extra in [0, 1] {
                    let total = logical + lanes.ilog2() as usize + extra;
                    let (weights, claim) = params.build_batched_weights_for(
                        logical, total, &[&query], &[vec![F::zero(); w]], gamma,
                    );
                    assert_eq!(claim, E::zero());
                    assert_eq!(weights.len(), 1 << total);
                    let (active, tail) = weights.split_at((1 << logical) * lanes);
                    for (row, dense) in active.chunks_exact(lanes).zip(expected.chunks_exact(w)) {
                        assert_eq!(&row[..w], dense);
                        assert!(row[w..].iter().all(Zero::is_zero));
                    }
                    assert!(tail.iter().all(Zero::is_zero));
                }
            }
        }
    }

    #[test]
    fn batched_weights_match_independent_dense_queries_at_every_prefix() {
        use algebra::GoldilocksExtension4 as E;
        use num_traits::{One, Zero};

        let (logical, w) = (6usize, 4usize);
        let params = Parameters::<F, E>::new(logical, w, 4, 32).unwrap();
        let first: Vec<_> = (0..logical).map(|i| random_pair(w, i as u64 + 70)).collect();
        let total = logical + w.ilog2() as usize;
        // random_pair uses small entries that also have a lazy representative.
        let lazy = |m: &Matrix<F>| {
            let words = m.values().iter().map(|x| F::new(0xffff_ffff_0000_0001 + x.value())).collect();
            Matrix::new(w, words).unwrap()
        };
        for prefix in 0..=logical {
            let mut other = first.clone();
            for pair in &mut other[..prefix] {
                pair.zero = lazy(&pair.zero);
                pair.one = lazy(&pair.one);
            }
            for (i, pair) in other[prefix..].iter_mut().enumerate() {
                *pair = random_pair(w, 101 + i as u64);
            }
            assert_eq!(first.iter().zip(&other).take_while(|(a, b)| a == b).count(), prefix);
            // The last query can shorten the prefix found for the first two.
            let batch = [first.as_slice(), first.as_slice(), other.as_slice()];
            let challenge = E::from_base_fn(|d| F::new(17 + 71 * d as u64));
            for (count, gamma) in [
                (0, challenge),
                (1, challenge),
                (3, challenge),
                (3, E::zero()),
                (3, E::one()),
            ] {
                let queries = &batch[..count];
                let values: Vec<Vec<_>> = (0..count)
                    .map(|i| (0..w).map(|j| F::new((1 + i * w + j) as u64)).collect())
                    .collect();
                let mut expected = vec![E::zero(); 1 << total];
                let mut claim = E::zero();
                let mut power = E::one();
                for (query, value) in queries.iter().zip(&values) {
                    let mut rows = Vec::new();
                    for &v in value {
                        rows.push(power);
                        claim += power * E::from_base(v);
                        power *= gamma;
                    }
                    for pair in query.iter().rev() {
                        let mut next = Vec::with_capacity(2 * rows.len());
                        for row in rows.chunks_exact(w) {
                            for m in [&pair.zero, &pair.one] {
                                for j in 0..w {
                                    next.push((0..w).fold(E::zero(), |sum, i| {
                                        sum + row[i] * m.values()[i * w + j]
                                    }));
                                }
                            }
                        }
                        rows = next;
                    }
                    assert_eq!(rows.len(), expected.len());
                    for (dst, v) in expected.iter_mut().zip(rows) {
                        *dst += v;
                    }
                }
                let result = params.build_batched_weights_for(logical, total, queries, &values, gamma);
                assert_eq!(result, (expected, claim), "prefix={prefix}, count={count}");
            }
        }
    }

    #[test]
    fn final_cube_matches_materialized_weights_at_every_split() {
        use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
        use num_traits::Zero;

        let challenge = |i: usize| {
            E::from_base_fn(|d| F::new((17 + 29 * i + 71 * d) as u64))
        };
        let gamma = challenge(0);
        for (logical, width) in [(7usize, 4usize), (6, 8)] {
            let q: Vec<_> = (0..logical).map(|i| random_pair(width, i as u64 + 70)).collect();
            let mut r = q.clone();
            r[logical - 1] = random_pair(width, 101);
            let queries = [q.as_slice(), r.as_slice(), q.as_slice()];
            let zeros = vec![vec![F::zero(); width]; queries.len()];
            for zk in [false, true] {
                let params = Parameters::<F, E>::new(logical, width, 4, 32)
                    .unwrap()
                    .with_zk_blinding(zk)
                    .unwrap();
                let total = logical + width.ilog2() as usize + usize::from(zk);
                let (full, _) = params.build_batched_weights_for(logical, total, &queries, &zeros, gamma);
                for tag in [None, Some(16), Some(32), Some(1 << (total - usize::from(zk)))] {
                    let mut expected = full.clone();
                    if let Some(n) = tag {
                        apply_ntt_transpose_to_weights::<F, E>(n, &mut expected).unwrap();
                    }
                    let mut alphas = Vec::new();
                    for depth in 0..=total {
                        let got = params.eval_batched_weights_on_final_cube_with_ntt(
                            logical, total, total - depth, &queries, gamma, &alphas, tag,
                        ).unwrap();
                        assert_eq!(got, expected, "width={width} tag={tag:?} zk={zk} depth={depth}");
                        if depth < total {
                            let a = challenge(depth + 1);
                            alphas.push(a);
                            expected = expected.chunks_exact(2)
                                .map(|pair| pair[0] + a * (pair[1] - pair[0]))
                                .collect();
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn coordinate_scratch_preserves_lazy_words_and_lane_order() {
        use algebra::{Goldilocks as F, GoldilocksExtension3, GoldilocksExtension4};
        use std::cell::Cell;

        fn check<E: AbstractExtensionField<F>>() {
            let raw = |i: usize, d: usize| u64::MAX - (i * E::D + d) as u64;
            let mut rows: Vec<E> = (0..67)
                .map(|i| E::from_base_fn(|d| F::new(raw(i, d))))
                .collect();
            let calls = Cell::new(0usize);
            let first_ptr = Cell::new(std::ptr::null());
            ntt_coordinates::<F, E>(&mut rows, |lane| {
                let d = calls.get();
                if d == 0 {
                    first_ptr.set(lane.as_ptr());
                }
                assert_eq!(first_ptr.get(), lane.as_ptr());
                for (i, v) in lane.iter().enumerate() {
                    assert!(!v.is_canonical());
                    assert_eq!(*v, F::new(raw(i, d)));
                }
                lane.rotate_left(d + 1);
                calls.set(d + 1);
            });
            assert_eq!(calls.get(), E::D);
            for (i, row) in rows.iter().enumerate() {
                for (d, v) in row.as_base_slice().iter().enumerate() {
                    assert!(!v.is_canonical());
                    assert_eq!(*v, F::new(raw((i + d + 1) % rows.len(), d)));
                }
            }
        }
        check::<GoldilocksExtension3>();
        check::<GoldilocksExtension4>();
    }

    #[test]
    fn extension_rows_match_dense_at_cutoffs() {
        use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
        use num_traits::Zero;
        let w = 3;
        let matrix = |c: u64, dense: bool| {
            Matrix::new(
                w,
                (0..w * w)
                    .map(|k| {
                        F::new(if dense {
                            k as u64 + c
                        } else if k / w == k % w {
                            c
                        } else {
                            0xffff_ffff_0000_0001
                        })
                    })
                    .collect(),
            )
            .unwrap()
        };
        for (a, b, dense) in [
            (0, 0, false),
            (0, 3, false),
            (2, 0, false),
            (5, 7, false),
            (0, 1, true),
        ] {
            let pair = MatrixPair {
                zero: matrix(a, false),
                one: matrix(b, dense),
            };
            for cells in [0usize, 1, 1023, 1024, 1025, 2047, 2048, 2049] {
                let src: Vec<E> = (0..cells * w)
                    .map(|i| E::from_base_fn(|d| F::new(u64::MAX - (4 * i + d) as u64)))
                    .collect();
                let mut dst = vec![E::from_base(F::new(123)); 2 * src.len()];
                expand_extension_rows(&pair, w, cells, &src, &mut dst);
                for (r, chunk) in src.chunks_exact(w).zip(dst.chunks_exact(2 * w)) {
                    for (m, out) in [&pair.zero, &pair.one]
                        .into_iter()
                        .zip(chunk.chunks_exact(w))
                    {
                        for j in 0..w {
                            let z =
                                (0..w).fold(E::zero(), |acc, i| acc + r[i] * m.values()[i * w + j]);
                            assert_eq!(out[j], z);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn query_kernel_classifies_all_positions_and_lazy_words() {
        use algebra::Goldilocks as F;
        let p = 0xffff_ffff_0000_0001u64;
        let zero = F::new(0);
        for w in [1usize, 2, 3, 4, 8] {
            let classify = |a: &[F], b: &[F]| match query_kernel(a, b, w, zero, |x, y| x == y) {
                QueryKernel::Dense(x, y) => {
                    assert_eq!((x, y), (a, b));
                    None
                }
                QueryKernel::Scalar(x, y) => Some((x, y)),
                QueryKernel::Zero => Some((zero, zero)),
            };
            let zeros = vec![F::new(p); w * w];
            assert!(matches!(
                query_kernel(&zeros, &zeros, w, zero, |x, y| x == y),
                QueryKernel::Zero
            ));
            let mut a = zeros.clone();
            for j in 0..w {
                a[j * w + j] = F::new(if j % 2 == 0 { p + 3 } else { 3 });
            }
            assert_eq!(classify(&a, &zeros), Some((F::new(3), zero)));
            assert_eq!(classify(&zeros, &a), Some((zero, F::new(3))));
            assert_eq!(classify(&a, &a), Some((F::new(3), F::new(3))));
            for k in 0..w * w {
                let mut bad = a.clone();
                bad[k] = F::new(9);
                assert_eq!(
                    classify(&a, &bad),
                    (w == 1).then_some((F::new(3), F::new(9)))
                );
                assert_eq!(
                    classify(&bad, &a),
                    (w == 1).then_some((F::new(9), F::new(3)))
                );
            }
        }
    }

    #[test]
    fn query_rows_match_matrix_products() {
        use algebra::Goldilocks as F;
        use num_traits::Zero;
        for w in [1usize, 2, 3, 4, 8] {
            let src: Vec<F> = (0..5 * w).map(|i| F::new(u64::MAX - i as u64)).collect();
            let m0: Vec<F> = (0..w * w).map(|i| F::new((13 * i + 3) as u64)).collect();
            let m1: Vec<F> = (0..w * w).map(|i| F::new((7 * i + 1) as u64)).collect();
            for scalar in [false, true] {
                let mut dst = vec![F::new(123); 2 * src.len()];
                expand_query_rows(w, &src, &mut dst, |row, j| {
                    if scalar {
                        (row[j] * m0[0], row[j] * m1[0])
                    } else {
                        query_dot_pair(row, &m0, &m1, j, F::zero(), |a, x, y| a + x * y)
                    }
                });
                for (k, row) in src.chunks_exact(w).enumerate() {
                    for (d, m) in [&m0, &m1].into_iter().enumerate() {
                        for j in 0..w {
                            let expected = if scalar {
                                row[j] * m[0]
                            } else {
                                (0..w).fold(F::zero(), |a, r| a + row[r] * m[w * r + j])
                            };
                            assert_eq!(dst[(2 * k + d) * w + j], expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn query_lane_reverses_pairs_and_doubles_prefixes() {
        for w in [1, 3, 8] {
            for lane in 0..w {
                for depth in 0..=4 {
                    let pairs = [2u64, 3, 5, 7];
                    let out = build_query_lane(
                        4,
                        w,
                        lane,
                        &pairs[..depth],
                        0,
                        1,
                        |pair: &u64, src: &[u64], dst: &mut [u64]| {
                            assert_eq!(dst.len(), 2 * src.len());
                            for (cell, children) in
                                src.chunks_exact(w).zip(dst.chunks_exact_mut(2 * w))
                            {
                                for j in 0..w {
                                    children[j] = cell[j];
                                    children[w + j] = cell[j] * pair;
                                }
                            }
                        },
                    );
                    assert_eq!(out.len(), 16 * w);
                    for (i, &value) in out.iter().enumerate() {
                        let mut expected = u64::from(i % w == lane && i / w < (1 << depth));
                        for (bit, factor) in pairs[..depth].iter().enumerate() {
                            if (i / w) & (1 << bit) != 0 {
                                expected *= factor;
                            }
                        }
                        assert_eq!(value, expected);
                    }
                }
            }
        }
    }

    #[test]
    fn virtual_ntt_weight_block_plan_boundaries() {
        for log in 0..usize::BITS {
            let n = 1usize << log;
            for size in [0, n - 1, n, n + 1, usize::MAX] {
                for len in [0, 1, n - 1, n, n + 1, 4095, 4096, 4097, usize::MAX] {
                    let expected = (size.is_power_of_two() && len % size == 0)
                        .then(|| (size.ilog2(), len >= 4096));
                    assert_eq!(weight_block_plan(size, len), expected, "{size}, {len}");
                }
            }
        }
    }

    #[test]
    fn virtual_ntt_scalar_lanes_match_block_transpose() {
        use algebra::{Goldilocks as F, GoldilocksExtension4 as E, transformation::AbstractNTT};
        use num_traits::Zero;

        // Incomplete chunks must fail before either path writes any weights.
        for (n, len) in [(0, 32), (24, 48), (32, 33), (1024, 4097)] {
            let mut lane = vec![F::new(7); len];
            let mut weights = vec![E::from_base_fn(|d| F::new(d as u64 + 1)); len];
            let before = (lane.clone(), weights.clone());
            assert!(apply_ntt_transpose_to_base_weights(n, &mut lane).is_err());
            assert!(apply_ntt_transpose_to_weights::<F, E>(n, &mut weights).is_err());
            assert_eq!((lane, weights), before);
        }

        // Exercise the recursion cutoff and both sides of the parallel dispatch.
        for (n, blocks) in [(16usize, 3), (1024, 3), (1024, 4), (2048, 1), (2048, 3)] {
            let weights: Vec<E> = (0..n * blocks)
                .map(|i| E::from_base_fn(|d| {
                    let z = (4 * i + d) as u64;
                    F::new(z.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::MAX)
                }))
                .collect();
            let mut out = weights.clone();
            apply_ntt_transpose_to_weights::<F, E>(n, &mut out).unwrap();
            for d in 0..4 {
                let mut lane: Vec<F> = weights.iter().map(|v| v.as_base_slice()[d]).collect();
                apply_ntt_transpose_to_base_weights(n, &mut lane).unwrap();
                for (i, v) in out.iter().enumerate() {
                    assert_eq!(lane[i], v.as_base_slice()[d], "N={n} lane={d} index={i}");
                }
            }
            let native = F::get_ntt_table(n.ilog2()).unwrap();
            for (b, (w, wt)) in weights.chunks_exact(n).zip(out.chunks_exact(n)).enumerate() {
                let x: Vec<F> = (0..n).map(|i| F::new((i * i + b + 1) as u64)).collect();
                let mut y = x.clone();
                native.transform_slice(&mut y);
                let dot = |a: &[F], v: &[E]| {
                    a.iter().zip(v).fold(E::zero(), |s, (&c, &e)| s + e * c)
                };
                assert_eq!(dot(&y, w), dot(&x, wt), "N={n} block={b}");
            }
        }
    }

    #[test]
    fn transpose_lane_lazy_goldilocks_matches_wide_reduction() {
        let p = F::MODULUS_VALUE;
        let raw = [p, p + 1, p - 1, u64::MAX, u64::MAX - 1, 0, 1, 1 << 63];
        for n in [1usize, 2, 32, 1024, 4096] {
            for shift in 0..raw.len() {
                let input = |i: usize| raw[(i + shift) % raw.len()];
                let mut lane: Vec<_> = (0..n).map(|i| F::new(input(i))).collect();
                let scale = F::from(n);
                transpose_lane(&mut lane, scale, -scale, |a, b| a * b);
                for (j, result) in lane.iter().enumerate() {
                    let (index, factor) = if j == 0 { (0, n as u64) } else { (n - j, p - n as u64) };
                    let expected = (input(index) as u128 * factor as u128) % p as u128;
                    assert_eq!(result.value() as u128, expected, "n={n} j={j} shift={shift}");
                }
            }
        }
    }

    #[test]
    fn transpose_lane_matches_direct_formula() {
        for n in (1..=65).chain([1024, 4096]) {
            let mut lane: Vec<F> = (0..n).map(|i| F::new(i as u64 * 19 + 1)).collect();
            let input = lane.clone();
            let scale = F::from(n);
            transpose_lane(&mut lane, scale, -scale, |a, b| a * b);
            assert_eq!(lane[0], input[0] * scale);
            for j in 1..n {
                assert_eq!(lane[j], input[n - j] * -scale, "n={n} j={j}");
            }
        }
    }

    #[test]
    fn deferred_virtual_ntt_matches_explicit_ntt_and_rejects_tamper() {
        use crate::utils::hash::{Blake3Hash, Shake256Hash};
        use algebra::{Goldilocks, GoldilocksExtension4, transformation::AbstractNTT};
        use num_traits::Zero;
        use rand::{SeedableRng, rngs::StdRng};

        type F = Goldilocks;
        type E = GoldilocksExtension4;

        // 1. Verify exact transpose adjoint identity <NTT(c), w> == <c, NTT^T(w)> for N = 32 and 1024.
        for poly_size in [32usize, 1024] {
            let log_n = poly_size.ilog2();
            F::init_ntt_table(log_n).unwrap();
            let native = F::get_ntt_table(log_n).unwrap();
            let c: Vec<F> = (0..poly_size)
                .map(|i| F::new((i as u64 * 131 + 17) % 10007))
                .collect();
            let mut ntt_c = c.clone();
            native.transform_slice(&mut ntt_c);
            let w: Vec<E> = (0..poly_size)
                .map(|i| {
                    E::from_base_fn(|d| {
                        F::new(((i as u64 * 73 + d as u64 * 29 + 5) % 9973) + 1)
                    })
                })
                .collect();
            let lhs: E = ntt_c
                .iter()
                .zip(&w)
                .fold(E::zero(), |acc, (&a, &b)| acc + b * a);
            let mut wt = w.clone();
            ntt_transpose_ext::<F, E>(poly_size.ilog2(), &mut wt).unwrap();
            let rhs: E = c
                .iter()
                .zip(&wt)
                .fold(E::zero(), |acc, (&a, &b)| acc + b * a);
            assert_eq!(lhs, rhs, "NTT transpose adjoint mismatch at N={poly_size}");
        }

        // 2. Test Plain WHIR (Role-2 style, N=32) with SHAKE256-512 & ZK blinding,
        //    and LiftWHIR (Role-0 style, N=32, num_vars=12) with BLAKE3-512 & VEIL ZK!
        for (num_vars, poly_size, use_blake3) in [(7usize, 32usize, false), (12usize, 32usize, true)]
        {
            let width = 4usize;
            let log_n = poly_size.ilog2();
            F::init_ntt_table(log_n).unwrap();
            let native = F::get_ntt_table(log_n).unwrap();

            let params = Parameters::<F, E>::new(num_vars, width, 4, 32)
                .unwrap()
                .with_zk_blinding(true)
                .unwrap();

            let mut co_tables = Vec::new();
            let mut ev_tables = Vec::new();
            for t in 0..2 {
                let vals: Vec<F> = (0..(1usize << num_vars) * width)
                    .map(|i| F::new(((t + 1) as u64 * 53 + i as u64 * 23 + 7) % 1009))
                    .collect();
                let mut ev_vals = vals.clone();
                for poly in ev_vals.chunks_exact_mut(poly_size) {
                    native.transform_slice(poly);
                }
                co_tables.push(PackedTable::new(num_vars, width, vals).unwrap());
                ev_tables.push(PackedTable::new(num_vars, width, ev_vals).unwrap());
            }

            let q_ntt: Vec<MatrixPair<F>> = (0..num_vars)
                .map(|j| random_pair(width, 500 + j as u64))
                .collect();
            let q_direct: Vec<MatrixPair<F>> = (0..num_vars)
                .map(|j| random_pair(width, 600 + j as u64))
                .collect();

            let stages = vec![
                DeferredStageClaim {
                    table_indices: vec![0, 1],
                    queries: vec![q_ntt.clone()],
                    values_per_table: vec![
                        vec![ev_tables[0].evaluate(&q_ntt).unwrap()],
                        vec![ev_tables[1].evaluate(&q_ntt).unwrap()],
                    ],
                    ntt_poly_size: Some(poly_size),
                },
                DeferredStageClaim {
                    table_indices: vec![0],
                    queries: vec![q_direct.clone()],
                    values_per_table: vec![vec![co_tables[0].evaluate(&q_direct).unwrap()]],
                    ntt_poly_size: None,
                },
            ];

            let mut rng = StdRng::seed_from_u64(888);
            if use_blake3 {
                let (comms, states) =
                    <Parameters<F, E> as CanonicalPcs<F, Blake3Hash>>::commit_group(
                        &params, &co_tables, &mut rng,
                    )
                    .unwrap();
                let root_refs: Vec<_> = comms.iter().collect();
                let state_refs: Vec<_> = states.iter().collect();
                let mut pt = Transcript::<F>::new_classical(&[22u8; 64]);
                let proof = params
                    .open_deferred_multi_root::<Blake3Hash>(&mut pt, &root_refs, &state_refs, &stages)
                    .expect("open virtual-NTT lifted blake3");
                let mut vt = Transcript::<F>::new_classical(&[22u8; 64]);
                params
                    .verify_deferred_multi_root::<Blake3Hash>(&mut vt, &root_refs, &stages, &proof)
                    .expect("verify virtual-NTT lifted blake3");

                // Tamper claimed virtual-NTT evaluation -> must reject!
                let mut bad_stages = stages.clone();
                bad_stages[0].values_per_table[0][0][0] += F::new(1);
                let mut vt_bad = Transcript::<F>::new_classical(&[22u8; 64]);
                assert!(params
                    .verify_deferred_multi_root::<Blake3Hash>(
                        &mut vt_bad,
                        &root_refs,
                        &bad_stages,
                        &proof
                    )
                    .is_err());
            } else {
                let (comms, states) =
                    <Parameters<F, E> as CanonicalPcs<F, Shake256Hash>>::commit_group(
                        &params, &co_tables, &mut rng,
                    )
                    .unwrap();
                let root_refs: Vec<_> = comms.iter().collect();
                let state_refs: Vec<_> = states.iter().collect();
                let mut pt = Transcript::<F>::new_classical(&[33u8; 64]);
                let proof = params
                    .open_deferred_multi_root::<Shake256Hash>(&mut pt, &root_refs, &state_refs, &stages)
                    .expect("open virtual-NTT plain shake256");
                let mut vt = Transcript::<F>::new_classical(&[33u8; 64]);
                params
                    .verify_deferred_multi_root::<Shake256Hash>(&mut vt, &root_refs, &stages, &proof)
                    .expect("verify virtual-NTT plain shake256");

                let mut bad_stages = stages.clone();
                bad_stages[0].values_per_table[0][0][0] += F::new(1);
                let mut vt_bad = Transcript::<F>::new_classical(&[33u8; 64]);
                assert!(params
                    .verify_deferred_multi_root::<Shake256Hash>(
                        &mut vt_bad,
                        &root_refs,
                        &bad_stages,
                        &proof
                    )
                    .is_err());
            }
        }
    }
}
