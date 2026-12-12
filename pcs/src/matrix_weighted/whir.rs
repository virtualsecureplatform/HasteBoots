//! Ordered matrix-weighted canonical PCS adapter backed by WHIR
//! (`refs/2024-1586.pdf`, Construction 5.1 + Construction 5.5 batching).

use crate::{
    matrix_weighted::{Commitment, backend::CanonicalPcs},
    utils::hash::Hash,
    whir,
};
use algebra::{
    AbstractExtensionField, Field, NTTField,
    matrix_weighted::{Matrix, MatrixPair, PackedTable},
};
use helper::{FiatShamirTranscript, Transcript};
use rand::{CryptoRng, Rng};
use serde::{Deserialize, Serialize};

/// Invalid parameters, witness, or rejected WHIR opening.
pub use whir::Error;

/// Default log2 lift factor (`2^4 = 16` interleaved rows) used for large tables (`logical_vars >= 12`).
pub const DEFAULT_LIFT_VARS: usize = 4;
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

/// Multi-root opening proof sharing one ordered query list across `R` commitments.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MultiRootProof<F, E, O> {
    /// Small-table batched plain WHIR proof across all `R` commitments (1 WHIR proof + PoW).
    Plain(whir::SharedMultiRootProof<F, E, O>),
    /// Large-table batched LiftWHIR proof across all `R` commitments.
    Lifted(LiftMultiMatrixProof<F, E, O>),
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
        let inner = if logical_vars >= LIFT_MIN_LOGICAL_VARS {
            InnerParams::Lifted(whir::LiftParameters::<F, E>::new(
                total_vars,
                DEFAULT_LIFT_VARS,
                blowup,
                initial_queries,
            )?)
        } else {
            InnerParams::Plain(whir::Parameters::<F, E>::new(
                total_vars,
                blowup,
                initial_queries,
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
        })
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
        let mut inner = if self.logical_vars >= LIFT_MIN_LOGICAL_VARS {
            let mut lp = whir::LiftParameters::<F, E>::new(
                base_total_vars,
                DEFAULT_LIFT_VARS,
                blowup,
                initial_queries,
            )?;
            if enabled {
                let q = (lp.inner.domain_len(0) / 128).clamp(32, 4096);
                lp = lp.with_zk_tail(q)?;
            }
            InnerParams::Lifted(lp)
        } else {
            let target_total_vars = if enabled {
                base_total_vars
                    .checked_add(1)
                    .ok_or(Error("zk variable count overflow"))?
            } else {
                base_total_vars
            };
            InnerParams::Plain(whir::Parameters::<F, E>::new(
                target_total_vars,
                blowup,
                initial_queries,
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
        let raw_len = num_cells * padded_lanes;
        let raw_evals = if self.width == padded_lanes && canon_vals.len() == raw_len {
            canon_vals.to_vec()
        } else {
            let mut evals = vec![F::zero(); raw_len];
            for cell in 0..num_cells {
                let src = &canon_vals[cell * self.width..(cell + 1) * self.width];
                let dst = &mut evals[cell * padded_lanes..cell * padded_lanes + self.width];
                dst.copy_from_slice(src);
            }
            evals
        };
        if !self.zk_blinding {
            return Ok(raw_evals);
        }
        match &self.inner {
            InnerParams::Plain(_) => {
                let rng = rng.ok_or(Error("zk_blinding requires a cryptographic RNG"))?;
                let mut base_seed = [0u8; 32];
                rng.fill_bytes(&mut base_seed);
                let mut out = Vec::with_capacity(raw_len * 2);
                out.extend_from_slice(&raw_evals);
                let mut local_rng = StdRng::from_seed(base_seed);
                for _ in 0..raw_len {
                    let r: u64 = local_rng.random();
                    out.push(F::from(r as usize));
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
            InnerParams::Plain(_) => {
                let mut comms = Vec::with_capacity(tables.len());
                let mut states = Vec::with_capacity(tables.len());
                for t in tables {
                    let (c, s) = self.commit_with_rng::<H, R>(t, rng.as_deref_mut())?;
                    comms.push(c);
                    states.push(s);
                }
                Ok((comms, states))
            }
            InnerParams::Lifted(lp) => {
                use rayon::prelude::*;
                let mut canon_tables = Vec::with_capacity(tables.len());
                let mut evals_list = Vec::with_capacity(tables.len());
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
                    canon_tables.push(ct);
                    evals_list.push(evals);
                }
                let (whir_comms, whir_states) =
                    whir::lift_commit_group_with_rng::<F, E, H, R>(lp, evals_list, rng)?;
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
                        inner: InnerState::Lifted(s),
                        context,
                    })
                    .collect();
                Ok((comms, states))
            }
        }
    }

    fn canonical_claims(
        &self,
        queries: &[Vec<MatrixPair<F>>],
        values: &[Vec<F>],
    ) -> Result<(Vec<Vec<MatrixPair<F>>>, Vec<Vec<F>>), Error> {
        if queries.is_empty() || queries.len() != values.len() {
            return Err(Error("ordered query count"));
        }
        let mut out_q = Vec::with_capacity(queries.len());
        let mut out_v = Vec::with_capacity(values.len());
        for (query, value) in queries.iter().zip(values) {
            if query.len() != self.logical_vars || value.len() != self.width {
                return Err(Error("ordered query shape"));
            }
            let mut q = Vec::with_capacity(query.len());
            for pair in query {
                pair.validate(self.width)
                    .map_err(|_| Error("ordered matrix shape"))?;
                q.push(MatrixPair {
                    zero: Matrix::new(
                        self.width,
                        pair.zero
                            .values()
                            .iter()
                            .map(|v| v.canonicalized())
                            .collect(),
                    )
                    .unwrap(),
                    one: Matrix::new(
                        self.width,
                        pair.one
                            .values()
                            .iter()
                            .map(|v| v.canonicalized())
                            .collect(),
                    )
                    .unwrap(),
                });
            }
            out_q.push(q);
            out_v.push(value.iter().map(|v| v.canonicalized()).collect());
        }
        Ok((out_q, out_v))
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

        let expand_step = |pair: &MatrixPair<F>,
                           cur_cells: usize,
                           src: &[E],
                           dst: &mut [E]| {
            let m0 = pair.zero.values();
            let m1 = pair.one.values();
            let s0 = scalar_multiple(m0, w);
            let s1 = scalar_multiple(m1, w);
            if let (Some(c0), Some(c1)) = (s0, s1) {
                if c0.is_zero() && c1.is_zero() {
                    dst.fill(E::zero());
                } else if cur_cells >= 2048 {
                    dst.par_chunks_exact_mut(2 * w)
                        .zip(src.par_chunks_exact(w))
                        .for_each(|(out_pair, row)| {
                            let (out0, out1) = out_pair.split_at_mut(w);
                            if c0.is_zero() {
                                out0.fill(E::zero());
                                for j in 0..w {
                                    out1[j] = row[j] * c1;
                                }
                            } else if c1.is_zero() {
                                for j in 0..w {
                                    out0[j] = row[j] * c0;
                                }
                                out1.fill(E::zero());
                            } else {
                                for j in 0..w {
                                    let r = row[j];
                                    out0[j] = r * c0;
                                    out1[j] = r * c1;
                                }
                            }
                        });
                } else {
                    for (out_pair, row) in dst.chunks_exact_mut(2 * w).zip(src.chunks_exact(w)) {
                        let (out0, out1) = out_pair.split_at_mut(w);
                        if c0.is_zero() {
                            out0.fill(E::zero());
                            for j in 0..w {
                                out1[j] = row[j] * c1;
                            }
                        } else if c1.is_zero() {
                            for j in 0..w {
                                out0[j] = row[j] * c0;
                            }
                            out1.fill(E::zero());
                        } else {
                            for j in 0..w {
                                let r = row[j];
                                out0[j] = r * c0;
                                out1[j] = r * c1;
                            }
                        }
                    }
                }
            } else if cur_cells >= 1024 {
                dst.par_chunks_exact_mut(2 * w)
                    .zip(src.par_chunks_exact(w))
                    .for_each(|(out_pair, row)| {
                        let (out0, out1) = out_pair.split_at_mut(w);
                        row_mul_base_matrix_into(row, m0, w, out0);
                        row_mul_base_matrix_into(row, m1, w, out1);
                    });
            } else {
                for (out_pair, row) in dst.chunks_exact_mut(2 * w).zip(src.chunks_exact(w)) {
                    let (out0, out1) = out_pair.split_at_mut(w);
                    row_mul_base_matrix_into(row, m0, w, out0);
                    row_mul_base_matrix_into(row, m1, w, out1);
                }
            }
        };

        let mut total_claim = E::zero();
        let mut gamma_pow = E::one();
        let suffix_cells = 1usize << (target_logical_vars - common_prefix);
        let mut buf_a = vec![E::zero(); num_cells * w];
        let mut buf_b = vec![E::zero(); num_cells * w];

        // Expand each query over its unshared suffix and sum into `acc_buf` (size `suffix_cells * w`).
        if queries.len() == 1 {
            for (l, &v) in values[0].iter().enumerate() {
                buf_a[l] = gamma_pow;
                total_claim += gamma_pow * E::from_base(v);
                gamma_pow *= gamma;
            }
            let mut cur_cells = 1usize;
            for pair in queries[0].iter().rev() {
                expand_step(
                    pair,
                    cur_cells,
                    &buf_a[..cur_cells * w],
                    &mut buf_b[..cur_cells * 2 * w],
                );
                std::mem::swap(&mut buf_a, &mut buf_b);
                cur_cells *= 2;
            }
            debug_assert_eq!(cur_cells, num_cells);
        } else {
            let mut acc_buf = vec![E::zero(); suffix_cells * w];
            for (query, value) in queries.iter().zip(values) {
                for (l, &v) in value.iter().enumerate() {
                    buf_a[l] = gamma_pow;
                    total_claim += gamma_pow * E::from_base(v);
                    gamma_pow *= gamma;
                }
                let mut cur_cells = 1usize;
                for pair in query[common_prefix..].iter().rev() {
                    expand_step(
                        pair,
                        cur_cells,
                        &buf_a[..cur_cells * w],
                        &mut buf_b[..cur_cells * 2 * w],
                    );
                    std::mem::swap(&mut buf_a, &mut buf_b);
                    cur_cells *= 2;
                }
                debug_assert_eq!(cur_cells, suffix_cells);
                for (dst, &src) in acc_buf.iter_mut().zip(&buf_a[..suffix_cells * w]) {
                    *dst += src;
                }
            }
            buf_a[..suffix_cells * w].copy_from_slice(&acc_buf);
            let mut cur_cells = suffix_cells;
            for pair in queries[0][..common_prefix].iter().rev() {
                expand_step(
                    pair,
                    cur_cells,
                    &buf_a[..cur_cells * w],
                    &mut buf_b[..cur_cells * 2 * w],
                );
                std::mem::swap(&mut buf_a, &mut buf_b);
                cur_cells *= 2;
            }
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
                    dst[..w].copy_from_slice(row);
                });
        } else {
            for (dst, row) in weight_table[..active_len]
                .chunks_exact_mut(padded_lanes)
                .zip(buf_a.chunks_exact(w))
            {
                dst[..w].copy_from_slice(row);
            }
        }
        (weight_table, total_claim)
    }

    /// Verifier-side evaluation of `[w_0(all_alphas, b) for b in {0,1}^{m_M}]`
    /// in `O(q * (n + 2^{m_M}) * W^2)` operations.
    fn eval_batched_weights_on_final_cube_for(
        &self,
        target_logical_vars: usize,
        target_total_vars: usize,
        m_final: usize,
        queries: &[&[MatrixPair<F>]],
        gamma: E,
        all_alphas: &[E],
    ) -> Result<Vec<E>, Error> {
        let final_len = 1usize << m_final;
        let mut out = vec![E::zero(); final_len];
        let mut gamma_pow = E::one();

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
                let scale = E::one() - cell_prefix_alphas[target_logical_vars];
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
                if st.tree.root != root.root {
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
                let mut canon_queries_opt: Option<Vec<Vec<MatrixPair<F>>>> = None;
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
                    if st.tree.root != roots[t].root {
                        return Err(Error("source context or root mismatch"));
                    }
                    let (cq, cv) = self.canonical_claims(queries, &values_per_root[t])?;
                    for (q, expected_v) in cq.iter().zip(&cv) {
                        let got = states[t]
                            .table
                            .evaluate(q)
                            .map_err(|_| Error("plain multi-root evaluation"))?;
                        let got_canon: Vec<F> = got.into_iter().map(|x| x.canonicalized()).collect();
                        if got_canon != *expected_v {
                            return Err(Error("false ordered source claim"));
                        }
                    }
                    if canon_queries_opt.is_none() {
                        canon_queries_opt = Some(cq);
                    }
                    canon_values_per_root.push(cv);
                    plain_states.push(st);
                    root_digests.push(roots[t].root);
                }
                let canon_queries = canon_queries_opt.unwrap();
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
                let mut canon_queries_opt: Option<Vec<Vec<MatrixPair<F>>>> = None;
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
                    let (cq, cv) = self.canonical_claims(queries, &values_per_root[t])?;
                    if canon_queries_opt.is_none() {
                        canon_queries_opt = Some(cq);
                    }
                    canon_values_per_root.push(cv);
                    lift_states.push(st);
                    root_digests.push(roots[t].root);
                }
                let canon_queries = canon_queries_opt.unwrap();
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
                let mut canon_queries_opt: Option<Vec<Vec<MatrixPair<F>>>> = None;
                let mut canon_values_per_root = Vec::with_capacity(num_tables);
                let mut root_digests = Vec::with_capacity(num_tables);
                let mut whir_comms = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let (cq, cv) = self.canonical_claims(queries, &values_per_root[t])?;
                    if canon_queries_opt.is_none() {
                        canon_queries_opt = Some(cq);
                    }
                    canon_values_per_root.push(cv);
                    root_digests.push(roots[t].root);
                    whir_comms.push(whir::Commitment { root: roots[t].root });
                }
                let canon_queries = canon_queries_opt.unwrap();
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
                let mut canon_queries_opt: Option<Vec<Vec<MatrixPair<F>>>> = None;
                let mut canon_values_per_root = Vec::with_capacity(num_tables);
                let mut root_digests = Vec::with_capacity(num_tables);
                let mut whir_comms = Vec::with_capacity(num_tables);
                for t in 0..num_tables {
                    let (cq, cv) = self.canonical_claims(queries, &values_per_root[t])?;
                    if canon_queries_opt.is_none() {
                        canon_queries_opt = Some(cq);
                    }
                    canon_values_per_root.push(cv);
                    root_digests.push(roots[t].root);
                    whir_comms.push(whir::Commitment { root: roots[t].root });
                }
                let canon_queries = canon_queries_opt.unwrap();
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
}

/// Return `Some(c)` if the `w x w` row-major matrix `vals` is `c * I_w`.
#[inline]
fn scalar_multiple<F: Field>(vals: &[F], w: usize) -> Option<F> {
    let diag = vals[0];
    for i in 0..w {
        let row = &vals[i * w..(i + 1) * w];
        for j in 0..w {
            let expected = if i == j { diag } else { F::zero() };
            if row[j] != expected {
                return None;
            }
        }
    }
    Some(diag)
}

/// Compute `row^T * M` into pre-allocated `out` slice (zero heap allocations).
#[inline]
fn row_mul_base_matrix_into<F, E>(row: &[E], vals: &[F], w: usize, out: &mut [E])
where
    F: Field,
    E: AbstractExtensionField<F>,
{
    for o in out.iter_mut() {
        *o = E::zero();
    }
    for i in 0..w {
        let r = row[i];
        let row_slice = &vals[i * w..(i + 1) * w];
        for j in 0..w {
            out[j] += r * row_slice[j];
        }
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
}
