//! Wave-11 True Zero-Wire `--wired` DAG Proof for Protocol-18/19 (`ZeroWireWiredV18Proof`):
//!
//! Eliminates **100% of `internal_gate_outputs`** (`-5.7 KiB/gate`, `-723 KiB` at `K=128`,
//! `-1.45 MiB` at `K=256`) from wired `GeneralWiredProgram` proofs with ZERO heuristics,
//! strictly `pow_bits = 0`, zero MCA, and full optional `--zk` zero-knowledge hiding of every
//! internal wire ciphertext!
//!
//! Architecture:
//! 1. **Phase A (Wire + Goldilocks Modulus-Switching Commit `W_1`)**:
//!    Commits `out_ct` + exact Goldilocks `2^{32}` modulus-switching witness (`a_0..a_7`, `r_0..r_7`,
//!    `rot_lo`, `rot_hi`, `c0_lo`, `c0_hi`, `is_wrap`, `inv_a`, `inv_r`) in ONE joint LiftWHIR tree
//!    (`W_1`) BEFORE `v18` runs (with optional VEIL `q`-tail ZK + `b = 1` blinding half under `--zk`).
//! 2. **Phase B (`v18` Hypercube-Stacked PBS in Zero-Wire Mode)**:
//!    Runs `v18` absorbing `W_1.root` (and NO internal gate ciphertexts, plans, or outputs!),
//!    emitting `4 * width` field elements `(init_ntt_at_q, init_b0_at_q, delta_at_q, ks_target_at_q)`.
//! 3. **Phase C (Lookup + Batched Degree-4 Sumcheck + ONE LiftWHIR Opening)**:
//!    - Commits `W_val` (`Δ_row(rot)` at `j < lwe`, `Init_ntt_row(lut_id, rot)` & `Init_b0` at `j == lwe`)
//!      and `W_lu` (paired Haböck LogUp inverses + multiplicities for `[0..256)`, `T_rot`, `T_init`).
//!    - Runs ONE `dom_vars`-round degree-4 sumcheck (with CFS17 degree-4 ZK mask under `--zk`)
//!      simultaneously verifying:
//!      - Exact 2-equation Goldilocks `2^{32}` modulus switching (`eq1 == 0`, `eq2 == 0`),
//!      - Exact canonical `< P` checks `(1 - z_a * inv_a) * a_lo == 0`, `(1 - z_r * inv_r) * r_lo == 0`,
//!      - Exact wrap Booleanity `is_wrap * (1 - is_wrap) == 0` and `is_wrap * rot == 0`,
//!      - All paired byte-range, `T_rot`, and `T_init` LogUp denominator identities,
//!      - All linear inner-product bindings (DAG `A_pub^T` wire routing, `program.outputs`,
//!        `ks_target_at_q`, `delta_at_q`, `init_ntt_at_q`, `init_b0_at_q`, and all 3 LogUp global sums!).
//!    - Opens ALL tables of `W_1`, `W_val`, and `W_lu` at the single sumcheck terminal point `rho_sc`
//!      in ONE `whir::lift_prove_multi_root` call (`~40 KiB`, constant in `K`!).
use super::*;
use algebra::{AbstractExtensionField, Field, NTTField, matrix_weighted::MatrixPair};
use helper::{FiatShamirTranscript, Transcript};
use pcs::{
    classical_profile::ProfileParameters,
    matrix_weighted::whir::Parameters as MwWhirParams,
    utils::hash::{Digest512, Hash},
    whir::{
        self, Commitment as WhirCommitment, LiftMultiRootProof, LiftParameters, LiftState,
        Parameters as WhirParams, ZkProof, ZkState,
    },
};
use rand::{CryptoRng, Rng};
use serde::{Deserialize, Serialize};
use trace::pbs_trace::PBSTrace;

pub(super) const GOLDILOCKS_MODULUS: u128 = 0xFFFF_FFFF_0000_0001u128;
pub(super) const WIRE_LIFT_VARS: usize = 4; // 16 rows per LiftWHIR table
pub(super) const WIRE_TABLE_ROWS: usize = 1usize << WIRE_LIFT_VARS;
const W1_ACTIVE_COLS: usize = 24;
pub(super) const W1_TABLES: usize = (W1_ACTIVE_COLS + WIRE_TABLE_ROWS - 1) / WIRE_TABLE_ROWS; // 2

// W_1 row indices (`0..24`):
pub(super) const COL_OUT_CT: usize = 0;
pub(super) const COL_A_BASE: usize = 1; // 1..9 (8 bytes)
pub(super) const COL_R_BASE: usize = 9; // 9..17 (8 bytes)
pub(super) const COL_ROT_LO: usize = 17;
pub(super) const COL_ROT_HI: usize = 18;
pub(super) const COL_C0_LO: usize = 19;
pub(super) const COL_C0_HI: usize = 20;
pub(super) const COL_IS_WRAP: usize = 21;
pub(super) const COL_INV_A: usize = 22;
pub(super) const COL_INV_R: usize = 23;

const NUM_BYTE_PAIRS: usize = 12; // 24 byte-range checks (23 distinct + 1 zero-pad)
const NUM_LU_EF_COLS: usize = NUM_BYTE_PAIRS + 5; // 12 h_byte + h_bt + h_rot_w + h_rot_t + h_init_w + h_init_t

/// Optional CFS17 degree-4 ZK sumcheck mask commitment + opening (used when `zk_mode == true`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZeroWireZkMaskProof<F: Field, EF: Field, O> {
    pub mask_comm: WhirCommitment<O>,
    pub mask_sum: EF,
    pub mask_at_rho: EF,
    pub mask_opening: ZkProof<F, EF, O>,
}

/// Complete Wave-11 **Zero-Wire** proof for a `GeneralWiredProgram`: **0 bytes** of
/// `internal_gate_outputs` (only public `program.inputs` and `program.outputs` are known to the verifier!).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZeroWireWiredV18Proof<F: Field, EF: Field, S, B, M, O = Digest512> {
    /// Wire + Goldilocks mod-switch commitments (`W_1`, `W1_TABLES = 2` joint-tree LiftWHIR roots).
    pub w1_comms: Vec<WhirCommitment<O>>,
    /// Claimed `v18` terminal evaluations bound by the zero-wire proof (`4 * width` field elements).
    pub init_ntt_at_q: Vec<F>,
    pub init_b0_at_q: Vec<F>,
    pub delta_at_q: Vec<F>,
    pub ks_target_at_q: Vec<F>,
    /// Lookup-value table commitments (`W_val`, `ceil((width + 1) / 16)` LiftWHIR roots).
    pub wval_comms: Vec<WhirCommitment<O>>,
    /// LogUp inverse + multiplicity table commitments (`W_lu`, `ceil((17*D + 3) / 16)` LiftWHIR roots).
    pub wlu_comms: Vec<WhirCommitment<O>>,
    /// Optional CFS17 degree-4 ZK mask proof (present iff `zk_mode == true`).
    pub zk_mask: Option<ZeroWireZkMaskProof<F, EF, O>>,
    /// `dom_vars` degree-4 sumcheck round polynomials `[g(0), g(1), g(2), g(3), g(4)]`.
    pub sumcheck_rounds: Vec<[EF; 5]>,
    /// Opened evaluations of every physical row of `W_1`, `W_val`, and `W_lu` at `rho_sc`.
    pub row_eval_claims: Vec<Vec<EF>>,
    /// ONE batched LiftWHIR multi-root opening across `W_1`, `W_val`, and `W_lu` at `eq(rho_sc)`!
    pub wire_opening: LiftMultiRootProof<F, EF, O>,
    /// Inner `Protocol-18` Hypercube-Stacked PBS proof (run in zero-wire mode!).
    pub v18_proof: classical::HypercubeVirtualGkrProof<F, EF, S, B, M, O>,
}

#[inline]
pub(super) fn check_goldilocks<F: NTTField>() -> Result<(), Error> {
    let p: u128 = F::MODULUS_VALUE.to_string().parse().map_err(convert)?;
    if p != GOLDILOCKS_MODULUS {
        return Err(error("ZeroWireWiredV18Proof requires Goldilocks 64-bit prime"));
    }
    Ok(())
}

#[inline]
pub(super) fn f_to_u64<F: Field>(x: F) -> Result<u64, Error> {
    let c = x.canonicalized();
    if let Some(to_le) = F::FIXED_LE_BYTES {
        let slice = [c];
        let bytes = to_le(&slice);
        if bytes.len() == 8 {
            return Ok(u64::from_le_bytes(bytes.try_into().unwrap()));
        }
    }
    c.value().to_string().parse::<u64>().map_err(convert)
}

#[inline]
pub(super) fn u64_to_f<F: Field>(v: u64) -> F {
    use algebra::AsInto;
    F::new(v.as_into())
}

/// Montgomery batch inversion over `EF` (replaces `N` field inversions with 1 inversion + `3N` muls).
pub(super) fn batch_invert_ef<EF: Field>(vals: &[EF]) -> Vec<EF> {
    let n = vals.len();
    if n == 0 {
        return Vec::new();
    }
    let mut prefix = Vec::with_capacity(n);
    let mut acc = EF::one();
    for &v in vals {
        prefix.push(acc);
        if !v.is_zero() {
            acc *= v;
        }
    }
    let mut inv_acc = acc.inv();
    let mut out = vec![EF::zero(); n];
    for i in (0..n).rev() {
        let v = vals[i];
        if !v.is_zero() {
            out[i] = inv_acc * prefix[i];
            inv_acc *= v;
        }
    }
    out
}

/// Precomputed extension-field constants for `eval_zero_wire_integrand` (computed ONCE per proof!).
#[derive(Clone, Copy)]
pub(super) struct ZeroWireConsts<EF: Field> {
    pub(super) c256: EF,
    pub(super) c2_16: EF,
    pub(super) c2_24: EF,
    pub(super) c2_32: EF,
    pub(super) c1020: EF,
    pub(super) c2_31_plus_32: EF,
    pub(super) c2_31_minus_2: EF,
}

impl<EF: Field> ZeroWireConsts<EF> {
    pub(super) fn new<F: Field>() -> Self
    where
        EF: AbstractExtensionField<F>,
    {
        let c256 = EF::from_base(u64_to_f::<F>(256));
        let c2_16 = EF::from_base(u64_to_f::<F>(1u64 << 16));
        let c2_24 = EF::from_base(u64_to_f::<F>(1u64 << 24));
        let c2_31 = EF::from_base(u64_to_f::<F>(1u64 << 31));
        let c2_32 = EF::from_base(u64_to_f::<F>(1u64 << 32));
        let c1020 = EF::from_base(u64_to_f::<F>(1020));
        let two = EF::one() + EF::one();
        Self {
            c256,
            c2_16,
            c2_24,
            c2_32,
            c1020,
            c2_31_plus_32: c2_31 + c2_32,
            c2_31_minus_2: c2_31 - two,
        }
    }
}

fn wire_domain_vars(k: usize, lwe: usize, n: usize, num_unique_luts: usize, zk_mode: bool) -> (usize, usize) {
    let l = lwe + 1;
    let m = 2 * n;
    let min_entries = (k * l).max(256).max(m).max(num_unique_luts * m).max(1024);
    let m_pad = min_entries.next_power_of_two();
    let w_vars = m_pad.ilog2() as usize;
    let dom_vars = w_vars + usize::from(zk_mode);
    (w_vars, dom_vars)
}

pub(super) fn build_wire_lift_params<F, EF>(
    role0: &MwWhirParams<F, EF>,
    dom_vars: usize,
    zk_mode: bool,
) -> Result<LiftParameters<F, EF>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
{
    let w = role0.whir();
    let total_vars = dom_vars + WIRE_LIFT_VARS;
    let mut lp = LiftParameters::<F, EF>::new(total_vars, WIRE_LIFT_VARS, w.blowup, w.queries[0])
        .map_err(convert)?;
    lp.inner = lp
        .inner
        .with_pow_bits(w.pow_bits)
        .and_then(|p| p.with_beep_samples(w.beep_samples))
        .map_err(convert)?;
    if zk_mode {
        let ood_dof = (lp.inner.beep_samples.max(2) * EF::D).max(16);
        let min_q = lp.inner.queries[0] * (1usize << lp.inner.folding_factors[0]) + ood_dof;
        lp = lp.with_zk_tail(min_q).map_err(convert)?;
    } else {
        lp = lp.with_unit_columns().map_err(convert)?;
    }
    Ok(lp)
}

pub(super) fn mask_logical_vars_deg4(n_vars: usize, ext_deg: usize) -> usize {
    let entries = (1 + 4 * n_vars) * ext_deg;
    entries.next_power_of_two().ilog2().max(4) as usize
}

pub(super) fn mask_zk_params<F, EF>(
    role2: &MwWhirParams<F, EF>,
    logical_vars: usize,
) -> Result<WhirParams<F, EF>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
{
    let w = role2.whir();
    WhirParams::<F, EF>::new_zk(logical_vars, w.blowup, w.queries[0], w.pow_bits)
        .and_then(|p| p.with_beep_samples(w.beep_samples))
        .map_err(convert)
}

pub(super) fn mask_weights_deg4<F: Field, EF: AbstractExtensionField<F>>(
    point: &[EF],
    gamma: EF,
    m_vars: usize,
) -> Vec<EF> {
    let n_vars = point.len();
    let len = 1usize << m_vars;
    let mut w = vec![EF::zero(); len];
    let mut pow2_n = EF::one();
    for _ in 0..n_vars {
        pow2_n += pow2_n;
    }
    let mut pow2_nm1 = EF::one();
    for _ in 1..n_vars {
        pow2_nm1 += pow2_nm1;
    }
    let c0_w = EF::one() + gamma * pow2_n;
    for d in 0..EF::D {
        w[d] = c0_w * EF::monomial(d);
    }
    for (i, &r) in point.iter().enumerate() {
        let r2 = r * r;
        let r3 = r2 * r;
        let r4 = r3 * r;
        let w1 = r + gamma * pow2_nm1;
        let w2 = r2 + gamma * pow2_nm1;
        let w3 = r3 + gamma * pow2_nm1;
        let w4 = r4 + gamma * pow2_nm1;
        let base = (1 + 4 * i) * EF::D;
        for d in 0..EF::D {
            let basis = EF::monomial(d);
            w[base + d] = w1 * basis;
            w[base + EF::D + d] = w2 * basis;
            w[base + 2 * EF::D + d] = w3 * basis;
            w[base + 3 * EF::D + d] = w4 * basis;
        }
    }
    w
}

/// Deduplicate public gate LUTs in deterministic first-seen order.
fn deduplicate_luts<F: Field>(program: &classical::GeneralWiredProgram<F>) -> (Vec<Vec<F>>, Vec<usize>) {
    let mut unique: Vec<Vec<F>> = Vec::new();
    let mut lut_ids = Vec::with_capacity(program.gates.len());
    for gate in &program.gates {
        if let Some(pos) = unique.iter().position(|u| u == &gate.lut) {
            lut_ids.push(pos);
        } else {
            lut_ids.push(unique.len());
            unique.push(gate.lut.clone());
        }
    }
    (unique, lut_ids)
}

/// Compute `M^T · v` where `M` is a `width × width` row-major base-field matrix and `v ∈ EF^{width}`.
#[inline]
pub(super) fn mat_transpose_mul_ext<F: Field, EF: AbstractExtensionField<F>>(
    m: &algebra::matrix_weighted::Matrix<F>,
    v: &[EF],
) -> Vec<EF> {
    let w = v.len();
    let mut out = vec![EF::zero(); w];
    let vals = m.values();
    for row in 0..w {
        let vr = v[row];
        if vr.is_zero() {
            continue;
        }
        let r_slice = &vals[row * w..(row + 1) * w];
        for col in 0..w {
            if !r_slice[col].is_zero() {
                out[col] += vr * EF::from_base(r_slice[col]);
            }
        }
    }
    out
}

fn mat_transpose_mul_base<F: Field>(
    m: &algebra::matrix_weighted::Matrix<F>,
    v: &[F],
) -> Vec<F> {
    let w = v.len();
    let mut out = vec![F::zero(); w];
    let vals = m.values();
    for row in 0..w {
        let vr = v[row];
        if vr.is_zero() {
            continue;
        }
        let r_slice = &vals[row * w..(row + 1) * w];
        for col in 0..w {
            if !r_slice[col].is_zero() {
                out[col] += vr * r_slice[col];
            }
        }
    }
    out
}

pub(super) fn backward_matrix_pair_weights_base<F: Field>(
    pairs: &[MatrixPair<F>],
    gamma: &[F],
) -> Vec<Vec<F>> {
    let mut cur = vec![gamma.to_vec()];
    for pair in pairs.iter().rev() {
        let mut next = Vec::with_capacity(cur.len() * 2);
        for v in &cur {
            next.push(mat_transpose_mul_base(&pair.zero, v));
            next.push(mat_transpose_mul_base(&pair.one, v));
        }
        cur = next;
    }
    cur
}

/// Propagate `gamma ∈ EF^{width}` backwards through `pairs` so that
/// `sum_{idx} <out[idx], table_cell[idx]> == <gamma, PackedTable::evaluate(pairs)>`!
pub(super) fn backward_matrix_pair_weights<F: Field, EF: AbstractExtensionField<F>>(
    pairs: &[MatrixPair<F>],
    gamma: &[EF],
) -> Vec<Vec<EF>> {
    let mut cur = vec![gamma.to_vec()];
    for pair in pairs.iter().rev() {
        let mut next = Vec::with_capacity(cur.len() * 2);
        for v in &cur {
            next.push(mat_transpose_mul_ext(&pair.zero, v));
            next.push(mat_transpose_mul_ext(&pair.one, v));
        }
        cur = next;
    }
    cur
}

/// Exact rotation `X^{(2N - t) % 2N} * LUT mod (X^N + 1)` matching `mono::initial_accumulator` bit-for-bit!
fn rotated_lut_half<F: Field>(lut: &[F], switched: usize) -> Vec<F> {
    let n = lut.len();
    let twice = 2 * n;
    let rotation = (twice - (switched % twice)) % twice;
    let mut out = vec![F::zero(); n];
    for (j, &value) in lut.iter().enumerate() {
        let at = (j + rotation) % twice;
        if at < n {
            out[at] += value;
        } else {
            out[at - n] -= value;
        }
    }
    out
}

/// Build `Init_ntt_row(u, t)` (`U * 2N` vectors of length `width`) and `Init_b0(u, t)` (`U * 2N` scalars)
/// using exact NTT evaluation at `q_poly`, matching `hypercube_init_ntt_gate_contribution` bit-for-bit!
pub(super) fn build_init_lookup_tables<F: NTTField>(
    unique_luts: &[Vec<F>],
    n: usize,
    width: usize,
    q_poly: &[MatrixPair<F>],
) -> Result<(Vec<Vec<F>>, Vec<F>), Error> {
    let c_vars = (n / width).ilog2() as usize;
    if q_poly.len() != c_vars {
        return Err(error("zero-wire init lookup q_poly mismatch"));
    }
    let log_n = n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    // Precompute linear functional `w_ntt[lane][i]` (`width × N`) for `PackedTable::evaluate(q_poly)`.
    let w_ntt: Vec<Vec<F>> = (0..width)
        .map(|lane| {
            let mut e = vec![F::zero(); width];
            e[lane] = F::one();
            let cells = backward_matrix_pair_weights_base::<F>(q_poly, &e);
            let mut flat = Vec::with_capacity(n);
            for cell in cells {
                flat.extend_from_slice(&cell);
            }
            flat
        })
        .collect();

    let m = 2 * n;
    let u_cnt = unique_luts.len();
    let mut init_ntt_rows = vec![vec![F::zero(); width]; u_cnt * m];
    let mut init_b0_rows = vec![F::zero(); u_cnt * m];
    for (u, lut) in unique_luts.iter().enumerate() {
        let half_res: Vec<(Vec<F>, F)> = (0..n)
            .into_par_iter()
            .map(|t| -> Result<(Vec<F>, F), Error> {
                let mut h1 = rotated_lut_half(lut, t);
                let b0 = h1[0];
                let native = F::get_ntt_table(log_n).map_err(convert)?;
                if h1.iter().any(|v| !v.is_zero()) {
                    native.transform_slice(&mut h1);
                }
                let mut eval = vec![F::zero(); width];
                for lane in 0..width {
                    let mut acc = F::zero();
                    for (&w_i, &v_i) in w_ntt[lane].iter().zip(h1.iter()) {
                        acc += w_i * v_i;
                    }
                    eval[lane] = acc;
                }
                Ok((eval, b0))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let base = u * m;
        for t in 0..n {
            let (ref eval, b0) = half_res[t];
            init_ntt_rows[base + t] = eval.clone();
            init_b0_rows[base + t] = b0;
            init_ntt_rows[base + n + t] = eval.iter().map(|&v| -v).collect();
            init_b0_rows[base + n + t] = -b0;
        }
    }
    Ok((init_ntt_rows, init_b0_rows))
}

/// Evaluate public `b_pub` (length `K * L`) and sparse strictly-lower-triangular DAG `A_pub`.
fn extract_public_dag<F: Field>(
    program: &classical::GeneralWiredProgram<F>,
    lwe: usize,
) -> Result<(Vec<F>, Vec<Vec<(usize, F)>>), Error> {
    let k = program.gates.len();
    let l = lwe + 1;
    if k == 0
        || program.output_gates.len() != program.outputs.len()
        || program.inputs.iter().any(|(a, _)| a.len() != lwe)
        || program.outputs.iter().any(|(a, _)| a.len() != lwe)
    {
        return Err(error("zero-wire program dimension mismatch"));
    }
    let mut b_pub = vec![F::zero(); k * l];
    let mut a_edges: Vec<Vec<(usize, F)>> = vec![Vec::new(); k];
    for (g, gate) in program.gates.iter().enumerate() {
        let base = g * l;
        b_pub[base + lwe] += gate.offset_b;
        for &(coeff, wref) in &gate.linear_inputs {
            match wref {
                classical::WireRef::ProgramInput(i) => {
                    let inp = program
                        .inputs
                        .get(i)
                        .ok_or_else(|| error("zero-wire input index out of bounds"))?;
                    for j in 0..lwe {
                        b_pub[base + j] += coeff * inp.0[j];
                    }
                    b_pub[base + lwe] += coeff * inp.1;
                }
                classical::WireRef::GateOutput(prev) => {
                    if prev >= g {
                        return Err(error("zero-wire gate DAG cycle or forward reference"));
                    }
                    a_edges[g].push((prev, coeff));
                }
            }
        }
    }
    Ok((b_pub, a_edges))
}

/// Build the combined linear weights `W_comb` on `(out_ct, a_0..a_7, val_0..val_{width-1}, val_b0)`
/// + the LogUp sum weights (constant `1` on `h_byte[0..12]`, `-1` on `h_bt`, etc.) and the exact
/// expected `target_comb`!
#[allow(clippy::too_many_arguments)]
fn build_combined_linear_weights<F, EF>(
    program: &classical::GeneralWiredProgram<F>,
    b_pub: &[F],
    a_edges: &[Vec<(usize, F)>],
    final_acc_b0s: &[F],
    n: usize,
    lwe: usize,
    padded_rounds: usize,
    width: usize,
    m_pad: usize,
    mono_query: &[MatrixPair<F>],
    q_fin_gate: &[MatrixPair<F>],
    ks_ext_query: &[MatrixPair<F>],
    init_ntt_at_q: &[F],
    init_b0_at_q: &[F],
    delta_at_q: &[F],
    ks_target_at_q: &[F],
    r_wire: &[EF],
    r_out: EF,
    gamma_lin: &[EF],
    gamma_delta: &[EF],
    gamma_init_ntt: &[EF],
    gamma_init_b0: &[EF],
    gamma_ks: &[EF],
) -> Result<
    (
        Vec<EF>,      // w_out_ct (len m_pad)
        Vec<EF>,      // w_in_a (len m_pad, applies to a_lo + 2^32 a_hi)
        Vec<Vec<EF>>, // w_val[0..width] (each len m_pad)
        Vec<EF>,      // w_val_b0 (len m_pad)
        EF,           // target_comb
    ),
    Error,
>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
{
    let k = program.gates.len();
    let l = lwe + 1;
    let k_pad = k.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let c_vars = (n / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let bias = mono::nand_lut::<F>(n, 1).map_err(convert)?[0];

    // gamma_lin layout:
    // [0]: DAG wire eq(r_wire)
    // [1]: public outputs
    // [2]: ks_target_at_q
    // [3]: delta_at_q
    // [4]: init_ntt_at_q
    // [5]: init_b0_at_q
    // [6..9]: LogUp global sums (byte, rot, init) — handled via constant scalar weights on W_lu!
    let g_wire = gamma_lin[0];
    let g_pub = gamma_lin[1];
    let g_ks = gamma_lin[2];
    let g_delta = gamma_lin[3];
    let g_init_ntt = gamma_lin[4];
    let g_init_b0 = gamma_lin[5];

    let mut w_out_ct = vec![EF::zero(); m_pad];
    let mut w_in_a = vec![EF::zero(); m_pad];
    let mut w_val: Vec<Vec<EF>> = (0..width).map(|_| vec![EF::zero(); m_pad]).collect();
    let mut w_val_b0 = vec![EF::zero(); m_pad];
    let mut target_comb = EF::zero();

    // 1. DAG wire consistency: <eq(r_wire), a_lo + 2^32 a_hi> - <A_pub^T eq(r_wire), out_ct> == <eq(r_wire), b_pub>
    let eq_wire = whir::build_eq_table(r_wire);
    for idx in 0..m_pad {
        w_in_a[idx] += g_wire * eq_wire[idx];
    }
    let mut b_pub_dot = EF::zero();
    for g in 0..k {
        let base = g * l;
        for j in 0..l {
            b_pub_dot += eq_wire[base + j] * EF::from_base(b_pub[base + j]);
        }
        for &(prev, coeff) in &a_edges[g] {
            let c_ef = g_wire * EF::from_base(coeff);
            let prev_base = prev * l;
            for j in 0..l {
                w_out_ct[prev_base + j] -= c_ef * eq_wire[base + j];
            }
        }
    }
    target_comb += g_wire * b_pub_dot;

    // 2. Public program outputs: sum_{idx_out, j} r_out^{...} * out_ct[og * L + j] == sum ... expected
    let mut r_pow = g_pub;
    for (&og, expected) in program.output_gates.iter().zip(&program.outputs) {
        if og >= k {
            return Err(error("zero-wire output gate index out of bounds"));
        }
        let base = og * l;
        for j in 0..lwe {
            w_out_ct[base + j] += r_pow;
            target_comb += r_pow * EF::from_base(expected.0[j]);
            r_pow *= r_out;
        }
        w_out_ct[base + lwe] += r_pow;
        target_comb += r_pow * EF::from_base(expected.1);
        r_pow *= r_out;
    }

    // 3. KS extraction target_at_ext_q binding
    let ks_cells = backward_matrix_pair_weights::<F, EF>(ks_ext_query, gamma_ks);
    let mut ks_w_flat = Vec::with_capacity(2 * k_pad * n);
    for cell in ks_cells {
        ks_w_flat.extend_from_slice(&cell);
    }
    let mut ks_const = EF::zero();
    for g in 0..k {
        let base = g * l;
        let lo_off = g * n;
        let hi_off = k_pad * n + g * n;
        w_out_ct[base] += g_ks * ks_w_flat[lo_off];
        for i in 1..lwe {
            w_out_ct[base + i] -= g_ks * ks_w_flat[lo_off + n - i];
        }
        w_out_ct[base + lwe] += g_ks * ks_w_flat[hi_off];
        ks_const += ks_w_flat[hi_off] * EF::from_base(-final_acc_b0s[g] - bias);
    }
    let mut ks_target_dot = EF::zero();
    for lane in 0..width {
        ks_target_dot += gamma_ks[lane] * EF::from_base(ks_target_at_q[lane]);
    }
    target_comb += g_ks * (ks_target_dot - ks_const);

    // 4. delta_at_q binding on val_0..val_{width-1} at j < lwe
    let total_mono_vars = c_vars + g_bits + r_vars + 1;
    let q_gate_round = &mono_query[c_vars..c_vars + g_bits + r_vars];
    let q_half = &mono_query[total_mono_vars - 1];
    let mut u_delta = mat_transpose_mul_ext(&q_half.zero, gamma_delta);
    let u_delta_1 = mat_transpose_mul_ext(&q_half.one, gamma_delta);
    for lane in 0..width {
        u_delta[lane] += u_delta_1[lane];
    }
    let w_gr = backward_matrix_pair_weights::<F, EF>(q_gate_round, &u_delta);
    for g in 0..k {
        let base = g * l;
        for r in 0..lwe {
            let wg = &w_gr[r * k_pad + g];
            for lane in 0..width {
                w_val[lane][base + r] += g_delta * wg[lane];
            }
        }
    }
    let mut delta_dot = EF::zero();
    for lane in 0..width {
        delta_dot += gamma_delta[lane] * EF::from_base(delta_at_q[lane]);
    }
    target_comb += g_delta * delta_dot;

    // 5. init_ntt_at_q binding on val_0..val_{width-1} at j == lwe
    let q_gate = &mono_query[c_vars..c_vars + g_bits];
    let q_round = &mono_query[c_vars + g_bits..c_vars + g_bits + r_vars];
    let mut u_init = mat_transpose_mul_ext(&q_half.one, gamma_init_ntt);
    for pair in q_round.iter().rev() {
        let mut next = mat_transpose_mul_ext(&pair.zero, &u_init);
        let n1 = mat_transpose_mul_ext(&pair.one, &u_init);
        for lane in 0..width {
            next[lane] += n1[lane];
        }
        u_init = next;
    }
    let w_init_g = backward_matrix_pair_weights::<F, EF>(q_gate, &u_init);
    for g in 0..k {
        let idx = g * l + lwe;
        for lane in 0..width {
            w_val[lane][idx] += g_init_ntt * w_init_g[g][lane];
        }
    }
    let mut init_ntt_dot = EF::zero();
    for lane in 0..width {
        init_ntt_dot += gamma_init_ntt[lane] * EF::from_base(init_ntt_at_q[lane]);
    }
    target_comb += g_init_ntt * init_ntt_dot;

    // 6. init_b0_at_q binding on val_b0 at j == lwe
    let w_b0_g = backward_matrix_pair_weights::<F, EF>(q_fin_gate, gamma_init_b0);
    for g in 0..k {
        w_val_b0[g * l + lwe] += g_init_b0 * w_b0_g[g][0];
    }
    let mut init_b0_dot = EF::zero();
    for lane in 0..width {
        init_b0_dot += gamma_init_b0[lane] * EF::from_base(init_b0_at_q[lane]);
    }
    target_comb += g_init_b0 * init_b0_dot;

    Ok((w_out_ct, w_in_a, w_val, w_val_b0, target_comb))
}

/// Evaluate the degree-4 sumcheck integrand at a single point given ALL column + public evaluations!
#[allow(clippy::too_many_arguments)]
#[inline]
fn eval_zero_wire_integrand<F: Field, EF: AbstractExtensionField<F>>(
    // W_1 columns (24)
    w1: &[EF],
    // W_val columns (width + 1)
    wval: &[EF],
    // W_lu EF columns (17) + multiplicity columns (3)
    h_byte: &[EF],
    h_bt: EF,
    h_rot_w: EF,
    h_rot_t: EF,
    h_init_w: EF,
    h_init_t: EF,
    m_byte: EF,
    m_rot: EF,
    m_init: EF,
    // Public column evaluations at this point:
    eq_sc_val: EF, // already includes `(1 - b)` when zk_mode!
    one_minus_b: EF,
    t_byte_v: EF,
    mask_byte_v: EF,
    is_a_v: EF,
    is_b_v: EF,
    lut_id_v: EF,
    t_rot_v: EF,
    mask_rot_v: EF,
    t_init_v: EF,
    mask_init_v: EF,
    w_out_ct_v: EF,
    w_in_a_v: EF,
    w_val_v: &[EF],
    w_val_b0_v: EF,
    // Constants / challenges:
    consts: &ZeroWireConsts<EF>,
    m_ef: EF,
    rot_lo_shift: EF,
    rot_hi_shift: EF,
    c0_hi_shift: EF,
    alpha_rot: EF,
    alpha_init: EF,
    zeta_b: EF,
    zeta_r: EF,
    zeta_i: EF,
    betas: &[EF],
    gamma_lu: &[EF; 3],
) -> EF {
    let width = wval.len() - 1;
    let c256 = consts.c256;
    let c2_16 = consts.c2_16;
    let c2_24 = consts.c2_24;
    let c2_32 = consts.c2_32;
    let c1020 = consts.c1020;

    let a_lo = w1[COL_A_BASE]
        + c256 * w1[COL_A_BASE + 1]
        + c2_16 * w1[COL_A_BASE + 2]
        + c2_24 * w1[COL_A_BASE + 3];
    let a_hi = w1[COL_A_BASE + 4]
        + c256 * w1[COL_A_BASE + 5]
        + c2_16 * w1[COL_A_BASE + 6]
        + c2_24 * w1[COL_A_BASE + 7];
    let r_lo = w1[COL_R_BASE]
        + c256 * w1[COL_R_BASE + 1]
        + c2_16 * w1[COL_R_BASE + 2]
        + c2_24 * w1[COL_R_BASE + 3];
    let r_hi = w1[COL_R_BASE + 4]
        + c256 * w1[COL_R_BASE + 5]
        + c2_16 * w1[COL_R_BASE + 6]
        + c2_24 * w1[COL_R_BASE + 7];

    let rot = w1[COL_ROT_LO] + c256 * w1[COL_ROT_HI];
    let is_wrap = w1[COL_IS_WRAP];
    let q = rot + m_ef * is_wrap;
    let c0_shifted = w1[COL_C0_LO] + c256 * w1[COL_C0_HI];
    let inv_a = w1[COL_INV_A];
    let inv_r = w1[COL_INV_R];

    let z_a = c1020 - (w1[COL_A_BASE + 4] + w1[COL_A_BASE + 5] + w1[COL_A_BASE + 6] + w1[COL_A_BASE + 7]);
    let z_r = c1020 - (w1[COL_R_BASE + 4] + w1[COL_R_BASE + 5] + w1[COL_R_BASE + 6] + w1[COL_R_BASE + 7]);

    let eq1 = m_ef * a_lo + consts.c2_31_plus_32 - q - r_lo - c2_32 * c0_shifted;
    let eq2 = m_ef * a_hi + consts.c2_31_minus_2 + c0_shifted + q - r_hi - c2_32 * q;
    let canon_a = (EF::one() - z_a * inv_a) * a_lo;
    let canon_r = (EF::one() - z_r * inv_r) * r_lo;
    let wrap_bool = is_wrap * (EF::one() - is_wrap);
    let wrap_rot = is_wrap * rot;

    let mut acc_zero = betas[0] * eq1
        + betas[1] * eq2
        + betas[2] * canon_a
        + betas[3] * canon_r
        + betas[4] * wrap_bool
        + betas[5] * wrap_rot;

    // 24 byte-range expressions paired into 12 checks:
    let byte_exprs: [EF; 24] = [
        w1[COL_A_BASE],
        w1[COL_A_BASE + 1],
        w1[COL_A_BASE + 2],
        w1[COL_A_BASE + 3],
        w1[COL_A_BASE + 4],
        w1[COL_A_BASE + 5],
        w1[COL_A_BASE + 6],
        w1[COL_A_BASE + 7],
        w1[COL_R_BASE],
        w1[COL_R_BASE + 1],
        w1[COL_R_BASE + 2],
        w1[COL_R_BASE + 3],
        w1[COL_R_BASE + 4],
        w1[COL_R_BASE + 5],
        w1[COL_R_BASE + 6],
        w1[COL_R_BASE + 7],
        w1[COL_ROT_LO],
        w1[COL_ROT_LO] + rot_lo_shift,
        w1[COL_C0_LO],
        w1[COL_ROT_HI],
        w1[COL_ROT_HI] + rot_hi_shift,
        w1[COL_C0_HI],
        w1[COL_C0_HI] + c0_hi_shift,
        EF::zero(),
    ];
    for p in 0..NUM_BYTE_PAIRS {
        let d0 = zeta_b - byte_exprs[2 * p];
        let d1 = zeta_b - byte_exprs[2 * p + 1];
        acc_zero += betas[6 + p] * (h_byte[p] * d0 * d1 - (d0 + d1));
    }
    let b_off = 6 + NUM_BYTE_PAIRS;
    // Byte table identity:
    acc_zero += betas[b_off] * (h_bt * (zeta_b - t_byte_v) - mask_byte_v * m_byte);

    // T_rot witness & table identities:
    let mut f_rot = rot;
    let mut ap = alpha_rot;
    for l in 0..width {
        f_rot += ap * wval[l];
        ap *= alpha_rot;
    }
    acc_zero += betas[b_off + 1] * (h_rot_w * (zeta_r - f_rot) - is_a_v);
    acc_zero += betas[b_off + 2] * (h_rot_t * (zeta_r - t_rot_v) - mask_rot_v * m_rot);

    // T_init witness & table identities:
    let mut f_init = lut_id_v + alpha_init * rot + (alpha_init * alpha_init) * wval[width];
    let mut ai = alpha_init * alpha_init * alpha_init;
    for l in 0..width {
        f_init += ai * wval[l];
        ai *= alpha_init;
    }
    acc_zero += betas[b_off + 3] * (h_init_w * (zeta_i - f_init) - is_b_v);
    acc_zero += betas[b_off + 4] * (h_init_t * (zeta_i - t_init_v) - mask_init_v * m_init);

    // Linear inner-product term (degree 2, scaled by `one_minus_b` via `w_*` having 0 on `b = 1`!):
    let mut lin = w_out_ct_v * w1[COL_OUT_CT] + w_in_a_v * (a_lo + c2_32 * a_hi) + w_val_b0_v * wval[width];
    for l in 0..width {
        lin += w_val_v[l] * wval[l];
    }
    // LogUp global sums (weighted by `one_minus_b` so `b = 1` blinding half does not contribute!):
    let mut h_byte_sum = EF::zero();
    for p in 0..NUM_BYTE_PAIRS {
        h_byte_sum += h_byte[p];
    }
    let lu_sums = gamma_lu[0] * (h_byte_sum - h_bt)
        + gamma_lu[1] * (h_rot_w - h_rot_t)
        + gamma_lu[2] * (h_init_w - h_init_t);

    eq_sc_val * acc_zero + lin + one_minus_b * lu_sums
}

/// Evaluate a degree-4 univariate polynomial given values at `0, 1, 2, 3, 4` at `r ∈ EF`.
pub(super) fn eval_deg4_lagrange<EF: Field>(vals: &[EF; 5], r: EF) -> EF {
    let pts = [
        EF::zero(),
        EF::one(),
        EF::one() + EF::one(),
        EF::one() + EF::one() + EF::one(),
        EF::one() + EF::one() + EF::one() + EF::one(),
    ];
    let mut res = EF::zero();
    for i in 0..5 {
        let mut num = EF::one();
        let mut den = EF::one();
        for j in 0..5 {
            if i != j {
                num *= r - pts[j];
                den *= pts[i] - pts[j];
            }
        }
        res += vals[i] * num * den.inv();
    }
    res
}

/// Pack `num_cols` base-field rows (each of length `dom_len`) into `num_tables` LiftWHIR flat buffers
/// (each `WIRE_TABLE_ROWS * dom_len`), filling unused rows with zeros (or random on `b = 1` under `zk_mode`).
pub(super) fn pack_rows_for_lift<F: Field, R: Rng + CryptoRng>(
    rows: &[Vec<F>],
    dom_len: usize,
    m_pad: usize,
    zk_mode: bool,
    rng: &mut R,
) -> Vec<Vec<F>> {
    let num_tables = (rows.len() + WIRE_TABLE_ROWS - 1) / WIRE_TABLE_ROWS;
    let mut out = Vec::with_capacity(num_tables);
    for t in 0..num_tables {
        let mut buf = vec![F::zero(); WIRE_TABLE_ROWS * dom_len];
        for r in 0..WIRE_TABLE_ROWS {
            let col = t * WIRE_TABLE_ROWS + r;
            let dst = &mut buf[r * dom_len..(r + 1) * dom_len];
            if col < rows.len() {
                dst.copy_from_slice(&rows[col]);
            } else if zk_mode {
                for slot in &mut dst[m_pad..dom_len] {
                    *slot = F::random(rng);
                }
            }
        }
        out.push(buf);
    }
    out
}

/// Prove a dependent `GeneralWiredProgram` with **ZERO `internal_gate_outputs`** (Wave-11 Zero-Wire)!
#[allow(clippy::too_many_arguments)]
pub fn prove_general_wired_v18_zero_wire_from_streamed<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    program: &classical::GeneralWiredProgram<F>,
    gate_outputs: Vec<(Vec<F>, F)>,
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    ZeroWireWiredV18Proof<
        F,
        EF,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::SingleProof,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::BatchProof,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    check_goldilocks::<F>()?;
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let profile_id = bundle.profile().id();
    if profile_id != setup.profile_id() || setup.hash_suite() != H::SUITE_ID {
        return Err(error("zero-wire profile or hash suite mismatch"));
    }
    let cfg = &setup.inner_ref().verifier().config;
    let lwe = cfg.lwe;
    let n = cfg.n;
    let m = 2 * n;
    let l = lwe + 1;
    let k = program.gates.len();
    let role0 = &bundle.roles()[0];
    let role2 = &bundle.roles()[2];
    let width = role0.width();
    let zk_mode = <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::is_zk_blinding(role0);
    let acc_shape = acc::Shape::new(n, lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();

    let (b_pub, a_edges) = extract_public_dag(program, lwe)?;
    let (unique_luts, lut_ids) = deduplicate_luts(program);
    let num_unique_luts = unique_luts.len();
    let (w_vars, dom_vars) = wire_domain_vars(k, lwe, n, num_unique_luts, zk_mode);
    let m_pad = 1usize << w_vars;
    let dom_len = 1usize << dom_vars;
    let wire_lp = build_wire_lift_params::<F, EF>(role0, dom_vars, zk_mode)?;

    // Validate `gate_outputs` against `program` and derive exact `GeneralPbsStatement`s for `v18`.
    if gate_outputs.len() != k || gate_outputs.iter().any(|(a, _)| a.len() != lwe) {
        return Err(error("zero-wire gate_outputs dimension mismatch"));
    }
    for (&og, expected_out) in program.output_gates.iter().zip(&program.outputs) {
        if og >= k || gate_outputs[og] != *expected_out {
            return Err(error("zero-wire public output mismatch"));
        }
    }
    let mut stmts = Vec::with_capacity(k);
    let mut in_ct = vec![F::zero(); k * l];
    let mut out_ct_flat = vec![F::zero(); k * l];
    for g in 0..k {
        if program.gates[g].lut.len() != n {
            return Err(error("zero-wire gate LUT length mismatch"));
        }
        let base = g * l;
        for j in 0..lwe {
            out_ct_flat[base + j] = gate_outputs[g].0[j].canonicalized();
        }
        out_ct_flat[base + lwe] = gate_outputs[g].1.canonicalized();
        for j in 0..l {
            let mut val = b_pub[base + j];
            for &(prev, coeff) in &a_edges[g] {
                val += coeff * out_ct_flat[prev * l + j];
            }
            in_ct[base + j] = val.canonicalized();
        }
        stmts.push(GeneralPbsStatement {
            input_a: in_ct[base..base + lwe].to_vec(),
            input_b: in_ct[base + lwe],
            lut: program.gates[g].lut.clone(),
            output_a: out_ct_flat[base..base + lwe].to_vec(),
            output_b: out_ct_flat[base + lwe],
        });
    }

    // Phase A: Build `W_1` (24 base-field columns of length `dom_len`) and commit in ONE joint tree!
    let mut w1_rows: Vec<Vec<F>> = (0..W1_ACTIVE_COLS)
        .map(|_| vec![F::zero(); dom_len])
        .collect();
    let mut rots_usize = vec![0usize; m_pad];
    let p_u128 = GOLDILOCKS_MODULUS;
    let half_p = p_u128 / 2;
    let m_u128 = m as u128;
    let mut inv_table = [F::zero(); 1021];
    for z in 1..=1020 {
        inv_table[z] = u64_to_f::<F>(z as u64).inv();
    }
    let mut u8_f = [F::zero(); 256];
    let mut cur_f = F::zero();
    for slot in &mut u8_f {
        *slot = cur_f;
        cur_f += F::one();
    }

    for idx in 0..m_pad {
        let a_f = if idx < k * l { in_ct[idx] } else { F::zero() };
        let a_u64 = f_to_u64(a_f)?;
        let a_u128 = a_u64 as u128;
        let num = m_u128 * a_u128 + half_p;
        let q_u128 = num / p_u128;
        let rem_u64 = (num % p_u128) as u64;
        let is_wrap = usize::from(q_u128 == m_u128);
        let rot = (q_u128 % m_u128) as usize;
        rots_usize[idx] = rot;

        let a_lo = (a_u64 & 0xFFFF_FFFF) as u128;
        let r_lo = (rem_u64 & 0xFFFF_FFFF) as u128;
        let c0_num = m_u128 * a_lo + ((1u128 << 31) + (1u128 << 32)) - q_u128 - r_lo;
        debug_assert_eq!(c0_num % (1u128 << 32), 0);
        let c0_shifted = (c0_num >> 32) as usize;

        if idx < k * l {
            w1_rows[COL_OUT_CT][idx] = out_ct_flat[idx];
        }
        let mut sum_a_hi = 0usize;
        let mut sum_r_hi = 0usize;
        for b in 0..8 {
            let ab = ((a_u64 >> (8 * b)) & 0xFF) as usize;
            let rb = ((rem_u64 >> (8 * b)) & 0xFF) as usize;
            w1_rows[COL_A_BASE + b][idx] = u8_f[ab];
            w1_rows[COL_R_BASE + b][idx] = u8_f[rb];
            if b >= 4 {
                sum_a_hi += ab;
                sum_r_hi += rb;
            }
        }
        w1_rows[COL_ROT_LO][idx] = u8_f[rot & 0xFF];
        w1_rows[COL_ROT_HI][idx] = u8_f[rot >> 8];
        w1_rows[COL_C0_LO][idx] = u8_f[c0_shifted & 0xFF];
        w1_rows[COL_C0_HI][idx] = u8_f[c0_shifted >> 8];
        w1_rows[COL_IS_WRAP][idx] = u8_f[is_wrap];
        w1_rows[COL_INV_A][idx] = inv_table[1020 - sum_a_hi];
        w1_rows[COL_INV_R][idx] = inv_table[1020 - sum_r_hi];
    }
    if zk_mode {
        for row in &mut w1_rows {
            for slot in &mut row[m_pad..dom_len] {
                *slot = F::random(rng);
            }
        }
    }

    let w1_packed = pack_rows_for_lift(&w1_rows, dom_len, m_pad, zk_mode, rng);
    let (w1_comms, w1_states) =
        whir::lift_commit_group_with_rng::<F, EF, H, R>(&wire_lp, w1_packed, Some(rng))
            .map_err(convert)?;

    // Build shared parent transcript absorbing public `program` + `w1_comms` BEFORE `v18`!
    let mut trans = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    trans.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    trans.append_message(
        b"HasteBoots Wave-11 Zero-Wire v18",
        &(
            profile_id,
            H::SUITE_ID,
            k as u64,
            lwe as u64,
            n as u64,
            zk_mode,
            program,
            &w1_comms,
        ),
    );

    // Phase B: Run `v18` in Zero-Wire mode!
    let (v18_payload, aux, mut trans) = prove_hypercube_v18_streamed_zero_wire::<
        F,
        EF,
        H,
        MwWhirParams<F, EF>,
        R,
    >(
        &classical::parameters(bundle),
        setup.inner_ref(),
        &stmts,
        streamed,
        rng,
        stats,
        Some(trans),
    )?;
    let init_ntt_at_q = aux.init_ntt_at_q;
    let init_b0_at_q = aux.init_b0_at_q;
    let delta_at_q = aux.delta_at_q;
    let ks_target_at_q = aux.ks_target_at_q;
    let mono_query = aux.mono_query;
    let q_fin_gate = aux.q_fin_gate;
    let ks_ext_query = aux.ks_ext_query;

    trans.append_message(
        b"HasteBoots Wave-11 Zero-Wire v18 overrides",
        &(&init_ntt_at_q, &init_b0_at_q, &delta_at_q, &ks_target_at_q),
    );

    // Phase C: Build lookup tables `T_rot` (`M` rows) & `T_init` (`U * M` rows) from `mono_query`!
    let c_vars = (n / width).ilog2() as usize;
    let q_poly = &mono_query[..c_vars];
    let delta_rows_table = mono::eval_all_delta_rows::<F>(n, width, q_poly).map_err(convert)?;
    let (init_ntt_table, init_b0_table) =
        build_init_lookup_tables::<F>(&unique_luts, n, width, q_poly)?;

    // Build `W_val` (`width + 1` columns):
    let mut wval_rows: Vec<Vec<F>> = (0..width + 1).map(|_| vec![F::zero(); dom_len]).collect();
    for g in 0..k {
        let base = g * l;
        for r in 0..lwe {
            let idx = base + r;
            let row = &delta_rows_table[rots_usize[idx]];
            for lane in 0..width {
                wval_rows[lane][idx] = row[lane];
            }
        }
        let b_idx = base + lwe;
        let t_idx = lut_ids[g] * m + rots_usize[b_idx];
        let irow = &init_ntt_table[t_idx];
        for lane in 0..width {
            wval_rows[lane][b_idx] = irow[lane];
        }
        wval_rows[width][b_idx] = init_b0_table[t_idx];
    }
    if zk_mode {
        for row in &mut wval_rows {
            for slot in &mut row[m_pad..dom_len] {
                *slot = F::random(rng);
            }
        }
    }
    let wval_packed = pack_rows_for_lift(&wval_rows, dom_len, m_pad, zk_mode, rng);
    let (wval_comms, wval_states) =
        whir::lift_commit_group_with_rng::<F, EF, H, R>(&wire_lp, wval_packed, Some(rng))
            .map_err(convert)?;

    trans.append_message(b"HasteBoots Wave-11 Zero-Wire W_val comms", &wval_comms);

    // Fork extension-field transcript from parent transcript!
    let mut ext_seed = [0u8; 64];
    trans.get_challenge_bytes(b"HasteBoots Wave-11 Zero-Wire ext seed", &mut ext_seed);
    let mut ext_trans = Transcript::<EF>::new_direct_extension::<F>();
    ext_trans.append_message(b"HasteBoots Wave-11 Zero-Wire ext bind", &ext_seed.as_slice());

    let alpha_rot = ext_trans.get_challenge(b"zero-wire alpha_rot");
    let alpha_init = ext_trans.get_challenge(b"zero-wire alpha_init");
    let zeta_b = ext_trans.get_challenge(b"zero-wire zeta_b");
    let zeta_r = ext_trans.get_challenge(b"zero-wire zeta_r");
    let zeta_i = ext_trans.get_challenge(b"zero-wire zeta_i");

    // Precompute public fingerprinted lookup tables `T_rot` and `T_init`:
    let mut t_rot_ef = vec![EF::zero(); m_pad];
    for t in 0..m {
        let mut v = EF::from_base(u64_to_f::<F>(t as u64));
        let mut ap = alpha_rot;
        for lane in 0..width {
            v += ap * EF::from_base(delta_rows_table[t][lane]);
            ap *= alpha_rot;
        }
        t_rot_ef[t] = v;
    }
    let mut t_init_ef = vec![EF::zero(); m_pad];
    for u in 0..num_unique_luts {
        for t in 0..m {
            let idx = u * m + t;
            let mut v = EF::from_base(u64_to_f::<F>(u as u64))
                + alpha_init * EF::from_base(u64_to_f::<F>(t as u64))
                + (alpha_init * alpha_init) * EF::from_base(init_b0_table[idx]);
            let mut ai = alpha_init * alpha_init * alpha_init;
            for lane in 0..width {
                v += ai * EF::from_base(init_ntt_table[idx][lane]);
                ai *= alpha_init;
            }
            t_init_ef[idx] = v;
        }
    }

    // Compute exact LogUp multiplicities + paired inverses on `0..m_pad`!
    let rot_lo_bound = m.min(256);
    let rot_lo_shift_u = 256 - rot_lo_bound;
    let rot_hi_bound = m.div_ceil(256);
    let rot_hi_shift_u = 256 - rot_hi_bound;
    let c0_hi_bound = (m + 2).div_ceil(256);
    let c0_hi_shift_u = 256 - c0_hi_bound;

    let rot_lo_shift = EF::from_base(u64_to_f::<F>(rot_lo_shift_u as u64));
    let rot_hi_shift = EF::from_base(u64_to_f::<F>(rot_hi_shift_u as u64));
    let c0_hi_shift = EF::from_base(u64_to_f::<F>(c0_hi_shift_u as u64));

    let mut m_byte_cnt = vec![0u64; 256];
    let mut m_rot_cnt = vec![0u64; m];
    let mut m_init_cnt = vec![0u64; num_unique_luts * m];

    let mut h_byte_ef: Vec<Vec<EF>> = (0..NUM_BYTE_PAIRS).map(|_| vec![EF::zero(); dom_len]).collect();
    let mut h_bt_ef = vec![EF::zero(); dom_len];
    let mut h_rot_w_ef = vec![EF::zero(); dom_len];
    let mut h_rot_t_ef = vec![EF::zero(); dom_len];
    let mut h_init_w_ef = vec![EF::zero(); dom_len];
    let mut h_init_t_ef = vec![EF::zero(); dom_len];
    let mut m_byte_col = vec![F::zero(); dom_len];
    let mut m_rot_col = vec![F::zero(); dom_len];
    let mut m_init_col = vec![F::zero(); dom_len];

    // Precompute `1 / (zeta_b - b)`, `1 / (zeta_r - T_rot[t])`, `1 / (zeta_i - T_init[tidx])`
    // via Montgomery batch inversion (3 field inversions total instead of `~100,000`!).
    let zb_den: Vec<EF> = (0..256).map(|b| zeta_b - EF::from_base(u8_f[b])).collect();
    let inv_zb = batch_invert_ef(&zb_den);
    let zr_den: Vec<EF> = (0..m).map(|t| zeta_r - t_rot_ef[t]).collect();
    let inv_t_rot = batch_invert_ef(&zr_den);
    let zi_den: Vec<EF> = (0..num_unique_luts * m)
        .map(|tidx| zeta_i - t_init_ef[tidx])
        .collect();
    let inv_t_init = batch_invert_ef(&zi_den);

    for idx in 0..m_pad {
        let mut bytes24 = [0usize; 24];
        for b in 0..8 {
            bytes24[b] = f_to_u64(w1_rows[COL_A_BASE + b][idx])? as usize;
            bytes24[8 + b] = f_to_u64(w1_rows[COL_R_BASE + b][idx])? as usize;
        }
        let r_lo = f_to_u64(w1_rows[COL_ROT_LO][idx])? as usize;
        let r_hi = f_to_u64(w1_rows[COL_ROT_HI][idx])? as usize;
        let c_lo = f_to_u64(w1_rows[COL_C0_LO][idx])? as usize;
        let c_hi = f_to_u64(w1_rows[COL_C0_HI][idx])? as usize;
        bytes24[16] = r_lo;
        bytes24[17] = r_lo + rot_lo_shift_u;
        bytes24[18] = c_lo;
        bytes24[19] = r_hi;
        bytes24[20] = r_hi + rot_hi_shift_u;
        bytes24[21] = c_hi;
        bytes24[22] = c_hi + c0_hi_shift_u;
        bytes24[23] = 0;

        for p in 0..NUM_BYTE_PAIRS {
            let b0 = bytes24[2 * p];
            let b1 = bytes24[2 * p + 1];
            m_byte_cnt[b0] += 1;
            m_byte_cnt[b1] += 1;
            h_byte_ef[p][idx] = inv_zb[b0] + inv_zb[b1];
        }
    }
    for b in 0..256 {
        m_byte_col[b] = u64_to_f::<F>(m_byte_cnt[b]);
        h_bt_ef[b] = EF::from_base(m_byte_col[b]) * inv_zb[b];
    }

    // T_rot & T_init witness & table inverses (O(1) table lookup, ZERO per-element `.inv()`!):
    let mut is_a_vec = vec![F::zero(); m_pad];
    let mut is_b_vec = vec![F::zero(); m_pad];
    let mut lut_id_vec = vec![F::zero(); m_pad];
    for g in 0..k {
        let base = g * l;
        for r in 0..lwe {
            let idx = base + r;
            is_a_vec[idx] = F::one();
            let rot = rots_usize[idx];
            m_rot_cnt[rot] += 1;
            h_rot_w_ef[idx] = inv_t_rot[rot];
        }
        let b_idx = base + lwe;
        is_b_vec[b_idx] = F::one();
        lut_id_vec[b_idx] = u64_to_f::<F>(lut_ids[g] as u64);
        let tidx = lut_ids[g] * m + rots_usize[b_idx];
        m_init_cnt[tidx] += 1;
        h_init_w_ef[b_idx] = inv_t_init[tidx];
    }
    for t in 0..m {
        m_rot_col[t] = u64_to_f::<F>(m_rot_cnt[t]);
        h_rot_t_ef[t] = EF::from_base(m_rot_col[t]) * inv_t_rot[t];
    }
    for tidx in 0..num_unique_luts * m {
        m_init_col[tidx] = u64_to_f::<F>(m_init_cnt[tidx]);
        h_init_t_ef[tidx] = EF::from_base(m_init_col[tidx]) * inv_t_init[tidx];
    }

    if zk_mode {
        for v in h_byte_ef.iter_mut() {
            for slot in &mut v[m_pad..dom_len] {
                *slot = EF::random(rng);
            }
        }
        for v in [
            &mut h_bt_ef,
            &mut h_rot_w_ef,
            &mut h_rot_t_ef,
            &mut h_init_w_ef,
            &mut h_init_t_ef,
        ] {
            for slot in &mut v[m_pad..dom_len] {
                *slot = EF::random(rng);
            }
        }
        for v in [&mut m_byte_col, &mut m_rot_col, &mut m_init_col] {
            for slot in &mut v[m_pad..dom_len] {
                *slot = F::random(rng);
            }
        }
    }

    // Decompose `W_lu` into `17 * EF::D + 3` base-field rows and commit in ONE joint LiftWHIR tree!
    let mut wlu_rows: Vec<Vec<F>> = Vec::with_capacity(NUM_LU_EF_COLS * EF::D + 3);
    let lu_ef_slices: Vec<&[EF]> = h_byte_ef
        .iter()
        .map(Vec::as_slice)
        .chain([
            h_bt_ef.as_slice(),
            h_rot_w_ef.as_slice(),
            h_rot_t_ef.as_slice(),
            h_init_w_ef.as_slice(),
            h_init_t_ef.as_slice(),
        ])
        .collect();
    for ef_col in &lu_ef_slices {
        for d in 0..EF::D {
            wlu_rows.push(ef_col.iter().map(|v| v.as_base_slice()[d]).collect());
        }
    }
    wlu_rows.push(m_byte_col.clone());
    wlu_rows.push(m_rot_col.clone());
    wlu_rows.push(m_init_col.clone());

    let wlu_packed = pack_rows_for_lift(&wlu_rows, dom_len, m_pad, zk_mode, rng);
    let (wlu_comms, wlu_states) =
        whir::lift_commit_group_with_rng::<F, EF, H, R>(&wire_lp, wlu_packed, Some(rng))
            .map_err(convert)?;
    ext_trans.append_message(b"HasteBoots Wave-11 Zero-Wire W_lu comms", &wlu_comms);

    // Sample sumcheck challenges!
    let r_sc: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"zero-wire r_sc"))
        .collect();
    let r_wire: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"zero-wire r_wire"))
        .collect();
    let r_out = ext_trans.get_challenge(b"zero-wire r_out");
    let betas: Vec<EF> = (0..(6 + NUM_BYTE_PAIRS + 5))
        .map(|_| ext_trans.get_challenge(b"zero-wire beta"))
        .collect();
    let gamma_lin: Vec<EF> = (0..9)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_lin"))
        .collect();
    let gamma_delta: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_delta"))
        .collect();
    let gamma_init_ntt: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_init_ntt"))
        .collect();
    let gamma_init_b0: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_init_b0"))
        .collect();
    let gamma_ks: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_ks"))
        .collect();
    let gamma_lu = [gamma_lin[6], gamma_lin[7], gamma_lin[8]];

    // Build combined linear weight tables on `0..m_pad`!
    let (w_out_ct_lo, w_in_a_lo, w_val_lo, w_val_b0_lo, target_comb) =
        build_combined_linear_weights::<F, EF>(
            program,
            &b_pub,
            &a_edges,
            &v18_payload.final_acc_b0s,
            n,
            lwe,
            padded_rounds,
            width,
            m_pad,
            &mono_query,
            &q_fin_gate,
            &ks_ext_query,
            &init_ntt_at_q,
            &init_b0_at_q,
            &delta_at_q,
            &ks_target_at_q,
            &r_wire,
            r_out,
            &gamma_lin,
            &gamma_delta,
            &gamma_init_ntt,
            &gamma_init_b0,
            &gamma_ks,
        )?;

    // Optional CFS17 degree-4 ZK mask committed BEFORE the sumcheck rounds!
    let mut zk_mask_state: Option<(WhirParams<F, EF>, ZkState<F, H>, WhirCommitment<H::Output>, EF, Vec<[EF; 4]>, EF)> =
        None;
    let claimed_sum = if zk_mode {
        let m_vars = mask_logical_vars_deg4(dom_vars, EF::D);
        let mask_params = mask_zk_params::<F, EF>(role2, m_vars)?;
        let c0 = EF::random(rng);
        let mut mask_coeffs: Vec<[EF; 4]> = Vec::with_capacity(dom_vars);
        for _ in 0..dom_vars {
            mask_coeffs.push([
                EF::random(rng),
                EF::random(rng),
                EF::random(rng),
                EF::random(rng),
            ]);
        }
        let mut mask_flat = vec![F::zero(); 1usize << m_vars];
        for d in 0..EF::D {
            mask_flat[d] = c0.as_base_slice()[d];
        }
        for (i, cs) in mask_coeffs.iter().enumerate() {
            let base = (1 + 4 * i) * EF::D;
            for k_deg in 0..4 {
                for d in 0..EF::D {
                    mask_flat[base + k_deg * EF::D + d] = cs[k_deg].as_base_slice()[d];
                }
            }
        }
        let (mask_comm, mask_st) =
            whir::commit_zk::<F, EF, H, R>(&mask_params, &mask_flat, rng).map_err(convert)?;
        let mut pow2_n = EF::one();
        for _ in 0..dom_vars {
            pow2_n += pow2_n;
        }
        let mut pow2_nm1 = EF::one();
        for _ in 1..dom_vars {
            pow2_nm1 += pow2_nm1;
        }
        let mut mask_sum = c0 * pow2_n;
        for cs in &mask_coeffs {
            mask_sum += (cs[0] + cs[1] + cs[2] + cs[3]) * pow2_nm1;
        }
        ext_trans.append_message(
            b"HasteBoots Wave-11 Zero-Wire ZK mask",
            &(&mask_comm, &mask_sum),
        );
        zk_mask_state = Some((mask_params, mask_st, mask_comm, c0, mask_coeffs, mask_sum));
        target_comb + mask_sum
    } else {
        target_comb
    };

    // Prepare mutable EF fold buffers for the `dom_vars`-round degree-4 sumcheck!
    let mut cur_w1: Vec<Vec<EF>> = w1_rows
        .iter()
        .map(|r| r.iter().map(|&v| EF::from_base(v)).collect())
        .collect();
    let mut cur_wval: Vec<Vec<EF>> = wval_rows
        .iter()
        .map(|r| r.iter().map(|&v| EF::from_base(v)).collect())
        .collect();
    let mut cur_h_byte = h_byte_ef;
    let mut cur_h_bt = h_bt_ef;
    let mut cur_h_rot_w = h_rot_w_ef;
    let mut cur_h_rot_t = h_rot_t_ef;
    let mut cur_h_init_w = h_init_w_ef;
    let mut cur_h_init_t = h_init_t_ef;
    let mut cur_m_byte: Vec<EF> = m_byte_col.iter().map(|&v| EF::from_base(v)).collect();
    let mut cur_m_rot: Vec<EF> = m_rot_col.iter().map(|&v| EF::from_base(v)).collect();
    let mut cur_m_init: Vec<EF> = m_init_col.iter().map(|&v| EF::from_base(v)).collect();

    // Public tables padded to `dom_len` (`0` on `b = 1` half when `zk_mode`!):
    let mut cur_eq_sc = vec![EF::zero(); dom_len];
    let eq_sc_lo = whir::build_eq_table(&r_sc);
    cur_eq_sc[..m_pad].copy_from_slice(&eq_sc_lo);
    let mut cur_one_minus_b = vec![EF::zero(); dom_len];
    for v in &mut cur_one_minus_b[..m_pad] {
        *v = EF::one();
    }
    let mut cur_t_byte = vec![EF::zero(); dom_len];
    let mut cur_mask_byte = vec![EF::zero(); dom_len];
    for b in 0..256 {
        cur_t_byte[b] = EF::from_base(u8_f[b]);
        cur_mask_byte[b] = EF::one();
    }
    let mut cur_is_a = vec![EF::zero(); dom_len];
    let mut cur_is_b = vec![EF::zero(); dom_len];
    let mut cur_lut_id = vec![EF::zero(); dom_len];
    for idx in 0..m_pad {
        cur_is_a[idx] = EF::from_base(is_a_vec[idx]);
        cur_is_b[idx] = EF::from_base(is_b_vec[idx]);
        cur_lut_id[idx] = EF::from_base(lut_id_vec[idx]);
    }
    let mut cur_t_rot = vec![EF::zero(); dom_len];
    cur_t_rot[..m_pad].copy_from_slice(&t_rot_ef);
    let mut cur_mask_rot = vec![EF::zero(); dom_len];
    for idx in 0..m {
        cur_mask_rot[idx] = EF::one();
    }
    let mut cur_t_init = vec![EF::zero(); dom_len];
    cur_t_init[..m_pad].copy_from_slice(&t_init_ef);
    let mut cur_mask_init = vec![EF::zero(); dom_len];
    for idx in 0..num_unique_luts * m {
        cur_mask_init[idx] = EF::one();
    }
    let mut cur_w_out_ct = vec![EF::zero(); dom_len];
    cur_w_out_ct[..m_pad].copy_from_slice(&w_out_ct_lo);
    let mut cur_w_in_a = vec![EF::zero(); dom_len];
    cur_w_in_a[..m_pad].copy_from_slice(&w_in_a_lo);
    let mut cur_w_val: Vec<Vec<EF>> = w_val_lo
        .iter()
        .map(|src| {
            let mut v = vec![EF::zero(); dom_len];
            v[..m_pad].copy_from_slice(src);
            v
        })
        .collect();
    let mut cur_w_val_b0 = vec![EF::zero(); dom_len];
    cur_w_val_b0[..m_pad].copy_from_slice(&w_val_b0_lo);

    let consts = ZeroWireConsts::<EF>::new::<F>();
    let m_ef = EF::from_base(u64_to_f::<F>(m as u64));
    let mut sumcheck_rounds = Vec::with_capacity(dom_vars);
    let mut rho_sc = Vec::with_capacity(dom_vars);
    let mut mask_prefix_acc = zk_mask_state.as_ref().map_or(EF::zero(), |s| s.3);
    let mut mask_rem_sum = zk_mask_state.as_ref().map_or(EF::zero(), |s| {
        s.4.iter()
            .fold(EF::zero(), |acc, cs| acc + cs[0] + cs[1] + cs[2] + cs[3])
    });

    // Fold variable `round` (little-endian: pairs `(2*i, 2*i + 1)` match `whir::build_eq_table`!).
    let pts5 = [
        EF::zero(),
        EF::one(),
        EF::one() + EF::one(),
        EF::one() + EF::one() + EF::one(),
        EF::one() + EF::one() + EF::one() + EF::one(),
    ];

    let mut cur_len = dom_len;
    for round in 0..dom_vars {
        let half = cur_len / 2;
        let mut round_evals: [EF; 5] = (0..half)
            .into_par_iter()
            .fold(
                || {
                    (
                        [EF::zero(); 5],
                        [EF::zero(); W1_ACTIVE_COLS],
                        [EF::zero(); W1_ACTIVE_COLS],
                        vec![EF::zero(); width + 1],
                        vec![EF::zero(); width + 1],
                        [EF::zero(); NUM_BYTE_PAIRS],
                        [EF::zero(); NUM_BYTE_PAIRS],
                        vec![EF::zero(); width],
                        vec![EF::zero(); width],
                    )
                },
                |(
                    mut acc,
                    mut w1_pt,
                    mut w1_dv,
                    mut wval_pt,
                    mut wval_dv,
                    mut hb_pt,
                    mut hb_dv,
                    mut w_val_pt,
                    mut w_val_dv,
                ),
                 i| {
                    let i0 = 2 * i;
                    let i1 = i0 + 1;
                    for c in 0..W1_ACTIVE_COLS {
                        let v0 = cur_w1[c][i0];
                        w1_pt[c] = v0;
                        w1_dv[c] = cur_w1[c][i1] - v0;
                    }
                    for c in 0..width + 1 {
                        let v0 = cur_wval[c][i0];
                        wval_pt[c] = v0;
                        wval_dv[c] = cur_wval[c][i1] - v0;
                    }
                    for p in 0..NUM_BYTE_PAIRS {
                        let v0 = cur_h_byte[p][i0];
                        hb_pt[p] = v0;
                        hb_dv[p] = cur_h_byte[p][i1] - v0;
                    }
                    for l in 0..width {
                        let v0 = cur_w_val[l][i0];
                        w_val_pt[l] = v0;
                        w_val_dv[l] = cur_w_val[l][i1] - v0;
                    }
                    let mut h_bt_v = cur_h_bt[i0];
                    let h_bt_d = cur_h_bt[i1] - h_bt_v;
                    let mut h_rot_w_v = cur_h_rot_w[i0];
                    let h_rot_w_d = cur_h_rot_w[i1] - h_rot_w_v;
                    let mut h_rot_t_v = cur_h_rot_t[i0];
                    let h_rot_t_d = cur_h_rot_t[i1] - h_rot_t_v;
                    let mut h_init_w_v = cur_h_init_w[i0];
                    let h_init_w_d = cur_h_init_w[i1] - h_init_w_v;
                    let mut h_init_t_v = cur_h_init_t[i0];
                    let h_init_t_d = cur_h_init_t[i1] - h_init_t_v;
                    let mut m_byte_v = cur_m_byte[i0];
                    let m_byte_d = cur_m_byte[i1] - m_byte_v;
                    let mut m_rot_v = cur_m_rot[i0];
                    let m_rot_d = cur_m_rot[i1] - m_rot_v;
                    let mut m_init_v = cur_m_init[i0];
                    let m_init_d = cur_m_init[i1] - m_init_v;
                    let mut eq_sc_v = cur_eq_sc[i0];
                    let eq_sc_d = cur_eq_sc[i1] - eq_sc_v;
                    let mut omb_v = cur_one_minus_b[i0];
                    let omb_d = cur_one_minus_b[i1] - omb_v;
                    let mut t_byte_v = cur_t_byte[i0];
                    let t_byte_d = cur_t_byte[i1] - t_byte_v;
                    let mut mask_byte_v = cur_mask_byte[i0];
                    let mask_byte_d = cur_mask_byte[i1] - mask_byte_v;
                    let mut is_a_v = cur_is_a[i0];
                    let is_a_d = cur_is_a[i1] - is_a_v;
                    let mut is_b_v = cur_is_b[i0];
                    let is_b_d = cur_is_b[i1] - is_b_v;
                    let mut lut_id_v = cur_lut_id[i0];
                    let lut_id_d = cur_lut_id[i1] - lut_id_v;
                    let mut t_rot_v = cur_t_rot[i0];
                    let t_rot_d = cur_t_rot[i1] - t_rot_v;
                    let mut mask_rot_v = cur_mask_rot[i0];
                    let mask_rot_d = cur_mask_rot[i1] - mask_rot_v;
                    let mut t_init_v = cur_t_init[i0];
                    let t_init_d = cur_t_init[i1] - t_init_v;
                    let mut mask_init_v = cur_mask_init[i0];
                    let mask_init_d = cur_mask_init[i1] - mask_init_v;
                    let mut w_out_ct_v = cur_w_out_ct[i0];
                    let w_out_ct_d = cur_w_out_ct[i1] - w_out_ct_v;
                    let mut w_in_a_v = cur_w_in_a[i0];
                    let w_in_a_d = cur_w_in_a[i1] - w_in_a_v;
                    let mut w_val_b0_v = cur_w_val_b0[i0];
                    let w_val_b0_d = cur_w_val_b0[i1] - w_val_b0_v;

                    for t_idx in 0..5 {
                        acc[t_idx] += eval_zero_wire_integrand::<F, EF>(
                            &w1_pt,
                            &wval_pt,
                            &hb_pt,
                            h_bt_v,
                            h_rot_w_v,
                            h_rot_t_v,
                            h_init_w_v,
                            h_init_t_v,
                            m_byte_v,
                            m_rot_v,
                            m_init_v,
                            eq_sc_v,
                            omb_v,
                            t_byte_v,
                            mask_byte_v,
                            is_a_v,
                            is_b_v,
                            lut_id_v,
                            t_rot_v,
                            mask_rot_v,
                            t_init_v,
                            mask_init_v,
                            w_out_ct_v,
                            w_in_a_v,
                            &w_val_pt,
                            w_val_b0_v,
                            &consts,
                            m_ef,
                            rot_lo_shift,
                            rot_hi_shift,
                            c0_hi_shift,
                            alpha_rot,
                            alpha_init,
                            zeta_b,
                            zeta_r,
                            zeta_i,
                            &betas,
                            &gamma_lu,
                        );
                        if t_idx < 4 {
                            for c in 0..W1_ACTIVE_COLS {
                                w1_pt[c] += w1_dv[c];
                            }
                            for c in 0..width + 1 {
                                wval_pt[c] += wval_dv[c];
                            }
                            for p in 0..NUM_BYTE_PAIRS {
                                hb_pt[p] += hb_dv[p];
                            }
                            for l in 0..width {
                                w_val_pt[l] += w_val_dv[l];
                            }
                            h_bt_v += h_bt_d;
                            h_rot_w_v += h_rot_w_d;
                            h_rot_t_v += h_rot_t_d;
                            h_init_w_v += h_init_w_d;
                            h_init_t_v += h_init_t_d;
                            m_byte_v += m_byte_d;
                            m_rot_v += m_rot_d;
                            m_init_v += m_init_d;
                            eq_sc_v += eq_sc_d;
                            omb_v += omb_d;
                            t_byte_v += t_byte_d;
                            mask_byte_v += mask_byte_d;
                            is_a_v += is_a_d;
                            is_b_v += is_b_d;
                            lut_id_v += lut_id_d;
                            t_rot_v += t_rot_d;
                            mask_rot_v += mask_rot_d;
                            t_init_v += t_init_d;
                            mask_init_v += mask_init_d;
                            w_out_ct_v += w_out_ct_d;
                            w_in_a_v += w_in_a_d;
                            w_val_b0_v += w_val_b0_d;
                        }
                    }
                    (
                        acc,
                        w1_pt,
                        w1_dv,
                        wval_pt,
                        wval_dv,
                        hb_pt,
                        hb_dv,
                        w_val_pt,
                        w_val_dv,
                    )
                },
            )
            .map(|(acc, ..)| acc)
            .reduce(
                || [EF::zero(); 5],
                |mut a, b| {
                    for k_i in 0..5 {
                        a[k_i] += b[k_i];
                    }
                    a
                },
            );

        if let Some((_, _, _, _, ref mask_coeffs, _)) = zk_mask_state {
            let cs = mask_coeffs[round];
            mask_rem_sum -= cs[0] + cs[1] + cs[2] + cs[3];
            let rem_vars = dom_vars - 1 - round;
            let mut pow2_rem = EF::one();
            for _ in 0..rem_vars {
                pow2_rem += pow2_rem;
            }
            let mut pow2_rem_m1 = EF::one();
            for _ in 1..rem_vars {
                pow2_rem_m1 += pow2_rem_m1;
            }
            let suffix_const = if rem_vars == 0 {
                EF::zero()
            } else {
                mask_rem_sum * pow2_rem_m1
            };
            for (t_idx, &t) in pts5.iter().enumerate() {
                let t2 = t * t;
                let t3 = t2 * t;
                let t4 = t3 * t;
                let g_t = mask_prefix_acc + cs[0] * t + cs[1] * t2 + cs[2] * t3 + cs[3] * t4;
                round_evals[t_idx] += g_t * pow2_rem + suffix_const;
            }
        }

        if round == 0 && round_evals[0] + round_evals[1] != claimed_sum {
            return Err(error("zero-wire sumcheck initial sum mismatch"));
        }
        ext_trans.append_message(b"zero-wire sc round", &round_evals);
        let r = ext_trans.get_challenge(b"zero-wire sc r");
        sumcheck_rounds.push(round_evals);
        rho_sc.push(r);

        if let Some((_, _, _, _, ref mask_coeffs, _)) = zk_mask_state {
            let cs = mask_coeffs[round];
            let r2 = r * r;
            let r3 = r2 * r;
            let r4 = r3 * r;
            mask_prefix_acc += cs[0] * r + cs[1] * r2 + cs[2] * r3 + cs[3] * r4;
        }

        // Fold ALL vectors along variable `round` in parallel!
        let fold_in_place = |v: &mut Vec<EF>| {
            let next: Vec<EF> = (0..half)
                .map(|i| v[2 * i] + r * (v[2 * i + 1] - v[2 * i]))
                .collect();
            *v = next;
        };
        cur_w1.par_iter_mut().for_each(fold_in_place);
        cur_wval.par_iter_mut().for_each(fold_in_place);
        cur_h_byte.par_iter_mut().for_each(fold_in_place);
        cur_w_val.par_iter_mut().for_each(fold_in_place);
        [
            &mut cur_h_bt,
            &mut cur_h_rot_w,
            &mut cur_h_rot_t,
            &mut cur_h_init_w,
            &mut cur_h_init_t,
            &mut cur_m_byte,
            &mut cur_m_rot,
            &mut cur_m_init,
            &mut cur_eq_sc,
            &mut cur_one_minus_b,
            &mut cur_t_byte,
            &mut cur_mask_byte,
            &mut cur_is_a,
            &mut cur_is_b,
            &mut cur_lut_id,
            &mut cur_t_rot,
            &mut cur_mask_rot,
            &mut cur_t_init,
            &mut cur_mask_init,
            &mut cur_w_out_ct,
            &mut cur_w_in_a,
            &mut cur_w_val_b0,
        ]
        .into_par_iter()
        .for_each(fold_in_place);
        cur_len = half;
    }

    // Open optional CFS17 degree-4 ZK mask at `rho_sc`!
    let zk_mask = if let Some((mask_params, mask_st, mask_comm, _, _, mask_sum)) = zk_mask_state {
        let mask_at_rho = mask_prefix_acc;
        ext_trans.append_message(b"zero-wire mask_at_rho", &mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"zero-wire gamma_mask");
        let mw = mask_weights_deg4::<F, EF>(&rho_sc, gamma_mask, mask_logical_vars_deg4(dom_vars, EF::D));
        let mask_claim = mask_at_rho + gamma_mask * mask_sum;
        let mask_opening = whir::prove_zk::<F, EF, H, R>(
            &mask_params,
            &mut ext_trans,
            &mask_st,
            &mw,
            mask_claim,
            rng,
        )
        .map_err(convert)?;
        Some(ZeroWireZkMaskProof {
            mask_comm,
            mask_sum,
            mask_at_rho,
            mask_opening,
        })
    } else {
        None
    };

    // Build ONE batched LiftWHIR multi-root opening across `W_1`, `W_val`, and `W_lu` at `eq(rho_sc)`!
    let eq_rho = whir::build_eq_table(&rho_sc);
    let all_states: Vec<&LiftState<F, EF, H>> = w1_states
        .iter()
        .chain(wval_states.iter())
        .chain(wlu_states.iter())
        .collect();
    let row_eval_claims: Vec<Vec<EF>> = all_states
        .par_iter()
        .map(|st| {
            (0..WIRE_TABLE_ROWS)
                .map(|r| {
                    let row = &st.evals[r * dom_len..(r + 1) * dom_len];
                    let mut acc = EF::zero();
                    for (&v, &w) in row.iter().zip(eq_rho.iter()) {
                        acc += w * EF::from_base(v);
                    }
                    acc
                })
                .collect()
        })
        .collect();
    ext_trans.append_message(b"HasteBoots Wave-11 Zero-Wire row_evals", &row_eval_claims);
    let wire_opening = whir::lift_prove_multi_root::<F, EF, H>(
        &wire_lp,
        &mut ext_trans,
        &all_states,
        eq_rho,
        &row_eval_claims,
    )
    .map_err(convert)?;

    Ok(ZeroWireWiredV18Proof {
        w1_comms,
        init_ntt_at_q,
        init_b0_at_q,
        delta_at_q,
        ks_target_at_q,
        wval_comms,
        wlu_comms,
        zk_mask,
        sumcheck_rounds,
        row_eval_claims,
        wire_opening,
        v18_proof: classical::HypercubeVirtualGkrProof::from_parts(profile_id, v18_payload),
    })
}

/// Convenience wrapper accepting `Vec<PBSTrace<F>>` and streaming into `ZeroWireWiredV18Proof`.
#[allow(clippy::too_many_arguments)]
pub fn prove_general_wired_v18_zero_wire_consuming<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    program: &classical::GeneralWiredProgram<F>,
    gate_outputs: Vec<(Vec<F>, F)>,
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    ZeroWireWiredV18Proof<
        F,
        EF,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::SingleProof,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::BatchProof,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::MultiRootProof,
        H::Output,
    >,
    Error,
>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    let mut builder = classical::new_v18_streaming_builder(bundle, setup, traces.len())?;
    for tr in traces {
        builder.push_trace(tr)?;
    }
    prove_general_wired_v18_zero_wire_from_streamed::<F, EF, H, R>(
        bundle,
        setup,
        program,
        gate_outputs,
        builder,
        rng,
        stats,
    )
}

/// Verify a Wave-11 **Zero-Wire** `GeneralWiredProgram` proof (0 internal gate outputs!).
pub fn verify_general_wired_v18_zero_wire_with_hash<F, EF, H>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::VerifierSetup<H::Output>,
    program: &classical::GeneralWiredProgram<F>,
    proof: &ZeroWireWiredV18Proof<
        F,
        EF,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::SingleProof,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::BatchProof,
        <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::MultiRootProof,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    check_goldilocks::<F>()?;
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let profile_id = bundle.profile().id();
    if profile_id != setup.profile_id()
        || setup.hash_suite() != H::SUITE_ID
        || proof.v18_proof.profile_id() != profile_id
    {
        return Err(error("zero-wire v18 profile_id or hash suite mismatch"));
    }
    let cfg = &setup.inner_ref().config;
    let lwe = cfg.lwe;
    let n = cfg.n;
    let m = 2 * n;
    let l = lwe + 1;
    let k = program.gates.len();
    let role0 = &bundle.roles()[0];
    let role2 = &bundle.roles()[2];
    let width = role0.width();
    let zk_mode = <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::is_zk_blinding(role0);
    let acc_shape = acc::Shape::new(n, lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();

    let (b_pub, a_edges) = extract_public_dag(program, lwe)?;
    let (unique_luts, lut_ids) = deduplicate_luts(program);
    let num_unique_luts = unique_luts.len();
    let (w_vars, dom_vars) = wire_domain_vars(k, lwe, n, num_unique_luts, zk_mode);
    let m_pad = 1usize << w_vars;
    let wire_lp = build_wire_lift_params::<F, EF>(role0, dom_vars, zk_mode)?;

    let wval_tables = (width + 1 + WIRE_TABLE_ROWS - 1) / WIRE_TABLE_ROWS;
    let wlu_rows_cnt = NUM_LU_EF_COLS * EF::D + 3;
    let wlu_tables = (wlu_rows_cnt + WIRE_TABLE_ROWS - 1) / WIRE_TABLE_ROWS;
    let total_tables = W1_TABLES + wval_tables + wlu_tables;

    if proof.w1_comms.len() != W1_TABLES
        || proof.wval_comms.len() != wval_tables
        || proof.wlu_comms.len() != wlu_tables
        || proof.sumcheck_rounds.len() != dom_vars
        || proof.row_eval_claims.len() != total_tables
        || proof.row_eval_claims.iter().any(|v| v.len() != WIRE_TABLE_ROWS)
        || proof.init_ntt_at_q.len() != width
        || proof.init_b0_at_q.len() != width
        || proof.delta_at_q.len() != width
        || proof.ks_target_at_q.len() != width
    {
        return Err(error("zero-wire proof dimensions mismatch"));
    }

    let mut trans = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    trans.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    trans.append_message(
        b"HasteBoots Wave-11 Zero-Wire v18",
        &(
            profile_id,
            H::SUITE_ID,
            k as u64,
            lwe as u64,
            n as u64,
            zk_mode,
            program,
            &proof.w1_comms,
        ),
    );

    // Verify inner `v18` in Zero-Wire mode!
    let (mono_query, q_fin_gate, ks_ext_query, mut trans) =
        verify_hypercube_v18_zero_wire::<F, EF, H, MwWhirParams<F, EF>>(
            &classical::parameters(bundle),
            setup.inner_ref(),
            k,
            &proof.init_ntt_at_q,
            &proof.init_b0_at_q,
            &proof.delta_at_q,
            &proof.ks_target_at_q,
            proof.v18_proof.inner_ref(),
            Some(trans),
        )?;

    trans.append_message(
        b"HasteBoots Wave-11 Zero-Wire v18 overrides",
        &(
            &proof.init_ntt_at_q,
            &proof.init_b0_at_q,
            &proof.delta_at_q,
            &proof.ks_target_at_q,
        ),
    );
    trans.append_message(b"HasteBoots Wave-11 Zero-Wire W_val comms", &proof.wval_comms);

    let mut ext_seed = [0u8; 64];
    trans.get_challenge_bytes(b"HasteBoots Wave-11 Zero-Wire ext seed", &mut ext_seed);
    let mut ext_trans = Transcript::<EF>::new_direct_extension::<F>();
    ext_trans.append_message(b"HasteBoots Wave-11 Zero-Wire ext bind", &ext_seed.as_slice());

    let alpha_rot = ext_trans.get_challenge(b"zero-wire alpha_rot");
    let alpha_init = ext_trans.get_challenge(b"zero-wire alpha_init");
    let zeta_b = ext_trans.get_challenge(b"zero-wire zeta_b");
    let zeta_r = ext_trans.get_challenge(b"zero-wire zeta_r");
    let zeta_i = ext_trans.get_challenge(b"zero-wire zeta_i");

    ext_trans.append_message(b"HasteBoots Wave-11 Zero-Wire W_lu comms", &proof.wlu_comms);

    let r_sc: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"zero-wire r_sc"))
        .collect();
    let r_wire: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"zero-wire r_wire"))
        .collect();
    let r_out = ext_trans.get_challenge(b"zero-wire r_out");
    let betas: Vec<EF> = (0..(6 + NUM_BYTE_PAIRS + 5))
        .map(|_| ext_trans.get_challenge(b"zero-wire beta"))
        .collect();
    let gamma_lin: Vec<EF> = (0..9)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_lin"))
        .collect();
    let gamma_delta: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_delta"))
        .collect();
    let gamma_init_ntt: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_init_ntt"))
        .collect();
    let gamma_init_b0: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_init_b0"))
        .collect();
    let gamma_ks: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"zero-wire gamma_ks"))
        .collect();
    let gamma_lu = [gamma_lin[6], gamma_lin[7], gamma_lin[8]];

    let (w_out_ct_lo, w_in_a_lo, w_val_lo, w_val_b0_lo, target_comb) =
        build_combined_linear_weights::<F, EF>(
            program,
            &b_pub,
            &a_edges,
            &proof.v18_proof.inner_ref().final_acc_b0s,
            n,
            lwe,
            padded_rounds,
            width,
            m_pad,
            &mono_query,
            &q_fin_gate,
            &ks_ext_query,
            &proof.init_ntt_at_q,
            &proof.init_b0_at_q,
            &proof.delta_at_q,
            &proof.ks_target_at_q,
            &r_wire,
            r_out,
            &gamma_lin,
            &gamma_delta,
            &gamma_init_ntt,
            &gamma_init_b0,
            &gamma_ks,
        )?;

    let mut expected_sum = match (&proof.zk_mask, zk_mode) {
        (Some(zm), true) => {
            ext_trans.append_message(
                b"HasteBoots Wave-11 Zero-Wire ZK mask",
                &(&zm.mask_comm, &zm.mask_sum),
            );
            target_comb + zm.mask_sum
        }
        (None, false) => target_comb,
        _ => return Err(error("zero-wire ZK mask presence mismatch")),
    };

    // Verify all `dom_vars` degree-4 sumcheck rounds!
    let mut rho_sc = Vec::with_capacity(dom_vars);
    for round_evals in &proof.sumcheck_rounds {
        if round_evals[0] + round_evals[1] != expected_sum {
            return Err(error("zero-wire sumcheck round consistency failed"));
        }
        ext_trans.append_message(b"zero-wire sc round", round_evals);
        let r = ext_trans.get_challenge(b"zero-wire sc r");
        expected_sum = eval_deg4_lagrange(round_evals, r);
        rho_sc.push(r);
    }

    // Verify optional CFS17 degree-4 ZK mask opening!
    let mask_at_rho = if let Some(zm) = &proof.zk_mask {
        let m_vars = mask_logical_vars_deg4(dom_vars, EF::D);
        let mask_params = mask_zk_params::<F, EF>(role2, m_vars)?;
        ext_trans.append_message(b"zero-wire mask_at_rho", &zm.mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"zero-wire gamma_mask");
        let mw = mask_weights_deg4::<F, EF>(&rho_sc, gamma_mask, m_vars);
        let mask_claim = zm.mask_at_rho + gamma_mask * zm.mask_sum;
        whir::verify_zk::<F, EF, H, _>(
            &mask_params,
            &mut ext_trans,
            &zm.mask_comm,
            m_vars,
            mask_claim,
            &zm.mask_opening,
            |pt| {
                let eq = whir::build_eq_table(pt);
                Ok(mw
                    .iter()
                    .zip(eq.iter())
                    .fold(EF::zero(), |acc, (&a, &b)| acc + a * b))
            },
        )
        .map_err(convert)?;
        zm.mask_at_rho
    } else {
        EF::zero()
    };

    // Reconstruct opened column evaluations from `proof.row_eval_claims`!
    let flat_row = |table_start: usize, col: usize| -> EF {
        proof.row_eval_claims[table_start + col / WIRE_TABLE_ROWS][col % WIRE_TABLE_ROWS]
    };
    let mut w1_eval = [EF::zero(); W1_ACTIVE_COLS];
    for c in 0..W1_ACTIVE_COLS {
        w1_eval[c] = flat_row(0, c);
    }
    let mut wval_eval = vec![EF::zero(); width + 1];
    for c in 0..width + 1 {
        wval_eval[c] = flat_row(W1_TABLES, c);
    }
    let wlu_start = W1_TABLES + wval_tables;
    let reconstruct_ef = |ef_col_idx: usize| -> EF {
        let mut acc = EF::zero();
        for d in 0..EF::D {
            acc += flat_row(wlu_start, ef_col_idx * EF::D + d) * EF::monomial(d);
        }
        acc
    };
    let mut h_byte_eval = [EF::zero(); NUM_BYTE_PAIRS];
    for p in 0..NUM_BYTE_PAIRS {
        h_byte_eval[p] = reconstruct_ef(p);
    }
    let h_bt_eval = reconstruct_ef(NUM_BYTE_PAIRS);
    let h_rot_w_eval = reconstruct_ef(NUM_BYTE_PAIRS + 1);
    let h_rot_t_eval = reconstruct_ef(NUM_BYTE_PAIRS + 2);
    let h_init_w_eval = reconstruct_ef(NUM_BYTE_PAIRS + 3);
    let h_init_t_eval = reconstruct_ef(NUM_BYTE_PAIRS + 4);
    let m_base = NUM_LU_EF_COLS * EF::D;
    let m_byte_eval = flat_row(wlu_start, m_base);
    let m_rot_eval = flat_row(wlu_start, m_base + 1);
    let m_init_eval = flat_row(wlu_start, m_base + 2);

    // Evaluate ALL public columns at `rho_sc` (`eq_lo` on `0..w_vars`, scaled by `one_minus_b`)!
    let eq_rho_lo = whir::build_eq_table(&rho_sc[..w_vars]);
    let one_minus_b = if zk_mode {
        EF::one() - rho_sc[w_vars]
    } else {
        EF::one()
    };
    let mut eq_sc_val = one_minus_b;
    for i in 0..w_vars {
        let ri = r_sc[i];
        let si = rho_sc[i];
        eq_sc_val *= (EF::one() - ri) * (EF::one() - si) + ri * si;
    }

    let mut t_byte_v = EF::zero();
    let mut mask_byte_v = EF::zero();
    for b in 0..256 {
        let wb = one_minus_b * eq_rho_lo[b];
        t_byte_v += wb * EF::from_base(u64_to_f::<F>(b as u64));
        mask_byte_v += wb;
    }
    let mut is_a_v = EF::zero();
    let mut is_b_v = EF::zero();
    let mut lut_id_v = EF::zero();
    for g in 0..k {
        let base = g * l;
        for r in 0..lwe {
            is_a_v += one_minus_b * eq_rho_lo[base + r];
        }
        let wb = one_minus_b * eq_rho_lo[base + lwe];
        is_b_v += wb;
        lut_id_v += wb * EF::from_base(u64_to_f::<F>(lut_ids[g] as u64));
    }

    let c_vars = (n / width).ilog2() as usize;
    let q_poly = &mono_query[..c_vars];
    let delta_rows_table = mono::eval_all_delta_rows::<F>(n, width, q_poly).map_err(convert)?;
    let (init_ntt_table, init_b0_table) =
        build_init_lookup_tables::<F>(&unique_luts, n, width, q_poly)?;

    let mut t_rot_v = EF::zero();
    let mut mask_rot_v = EF::zero();
    for t in 0..m {
        let wt = one_minus_b * eq_rho_lo[t];
        let mut tv = EF::from_base(u64_to_f::<F>(t as u64));
        let mut ap = alpha_rot;
        for lane in 0..width {
            tv += ap * EF::from_base(delta_rows_table[t][lane]);
            ap *= alpha_rot;
        }
        t_rot_v += wt * tv;
        mask_rot_v += wt;
    }
    let mut t_init_v = EF::zero();
    let mut mask_init_v = EF::zero();
    for u in 0..num_unique_luts {
        for t in 0..m {
            let idx = u * m + t;
            let wt = one_minus_b * eq_rho_lo[idx];
            let mut tv = EF::from_base(u64_to_f::<F>(u as u64))
                + alpha_init * EF::from_base(u64_to_f::<F>(t as u64))
                + (alpha_init * alpha_init) * EF::from_base(init_b0_table[idx]);
            let mut ai = alpha_init * alpha_init * alpha_init;
            for lane in 0..width {
                tv += ai * EF::from_base(init_ntt_table[idx][lane]);
                ai *= alpha_init;
            }
            t_init_v += wt * tv;
            mask_init_v += wt;
        }
    }

    let dot_lo = |v: &[EF]| -> EF {
        let s = v
            .iter()
            .zip(eq_rho_lo.iter())
            .fold(EF::zero(), |acc, (&a, &b)| acc + a * b);
        one_minus_b * s
    };
    let w_out_ct_v = dot_lo(&w_out_ct_lo);
    let w_in_a_v = dot_lo(&w_in_a_lo);
    let w_val_v: Vec<EF> = w_val_lo.iter().map(|v| dot_lo(v)).collect();
    let w_val_b0_v = dot_lo(&w_val_b0_lo);

    let rot_lo_bound = m.min(256);
    let rot_hi_bound = m.div_ceil(256);
    let c0_hi_bound = (m + 2).div_ceil(256);
    let rot_lo_shift = EF::from_base(u64_to_f::<F>((256 - rot_lo_bound) as u64));
    let rot_hi_shift = EF::from_base(u64_to_f::<F>((256 - rot_hi_bound) as u64));
    let c0_hi_shift = EF::from_base(u64_to_f::<F>((256 - c0_hi_bound) as u64));
    let m_ef = EF::from_base(u64_to_f::<F>(m as u64));

    let consts = ZeroWireConsts::<EF>::new::<F>();
    let terminal = eval_zero_wire_integrand::<F, EF>(
        &w1_eval,
        &wval_eval,
        &h_byte_eval,
        h_bt_eval,
        h_rot_w_eval,
        h_rot_t_eval,
        h_init_w_eval,
        h_init_t_eval,
        m_byte_eval,
        m_rot_eval,
        m_init_eval,
        eq_sc_val,
        one_minus_b,
        t_byte_v,
        mask_byte_v,
        is_a_v,
        is_b_v,
        lut_id_v,
        t_rot_v,
        mask_rot_v,
        t_init_v,
        mask_init_v,
        w_out_ct_v,
        w_in_a_v,
        &w_val_v,
        w_val_b0_v,
        &consts,
        m_ef,
        rot_lo_shift,
        rot_hi_shift,
        c0_hi_shift,
        alpha_rot,
        alpha_init,
        zeta_b,
        zeta_r,
        zeta_i,
        &betas,
        &gamma_lu,
    ) + mask_at_rho;

    if terminal != expected_sum {
        return Err(error("zero-wire sumcheck terminal verification failed"));
    }

    // Verify ONE batched LiftWHIR multi-root opening across `W_1`, `W_val`, and `W_lu` at `eq(rho_sc)`!
    let all_comms: Vec<WhirCommitment<H::Output>> = proof
        .w1_comms
        .iter()
        .chain(proof.wval_comms.iter())
        .chain(proof.wlu_comms.iter())
        .cloned()
        .collect();
    ext_trans.append_message(b"HasteBoots Wave-11 Zero-Wire row_evals", &proof.row_eval_claims);
    whir::lift_verify_multi_root::<F, EF, H, _>(
        &wire_lp,
        &mut ext_trans,
        &all_comms,
        &proof.row_eval_claims,
        &proof.wire_opening,
        |all_alphas| {
            let mut pf = EF::one();
            for (&a, &b) in rho_sc.iter().zip(all_alphas.iter()) {
                pf *= (EF::one() - a) * (EF::one() - b) + a * b;
            }
            let mut cube = whir::build_eq_table(&rho_sc[all_alphas.len()..]);
            for v in &mut cube {
                *v *= pf;
            }
            Ok(cube)
        },
    )
    .map_err(convert)?;

    Ok(())
}
