//! Wave-13 **Arbitrary Server-Private LUT Entries** inside True Zero-Wire DAG ZKP
//! (`PrivateLutZeroWireV18Proof`):
//!
//! Goes beyond a public catalog of gate kinds: every PBS gate `g ∈ 0..K` in the DAG can execute
//! a **completely arbitrary server-private LUT polynomial `lut_g[0..N] ∈ F^N`** (e.g., proprietary
//! custom functions, private quantized NN activation tables, or arbitrary secret S-boxes) alongside
//! server-private primary plaintext inputs `m_i ∈ [0, p)` and `0` internal wire bytes!
//!
//! Algebraic Core (formally proved in `Protocol19ZeroWireAndPrivateCircuit.lean`):
//! - In `R = F[X] / (X^N + 1)`, the rotated initial accumulator half `H_g = rotated_lut_half(lut_g, rot_g)`
//!   satisfies the exact negacyclic NTT isomorphism:
//!   `NTT(H_g)[k] = NTT(X^{(2N - rot_g) % 2N})[k] · NTT(lut_g)[k]` for all `k ∈ 0..N`,
//!   and its constant term satisfies `H_g[0] = N⁻¹ · ∑_{k=0}^{N-1} NTT(H_g)[k]`!
//! - Server pre-commits `L_ntt[g, k] = NTT(lut_g)[k]` ONCE offline with a uniform `b = 1` blinding
//!   half (`lut_comm_root`), plus optional primary plaintexts `m_i` (`primary_comm_root`).
//! - Phase B2 runs a tiny `(log_n + g_bits + 1)`-round degree-3 CFS17 ZK-masked bilinear sumcheck
//!   proving `∑_{g, k} W_pub(g, k) · M_rot(g, k) · L_ntt(g, k) == ⟨eta, (init_ntt_at_q, init_b0_at_q)⟩`
//!   at terminal point `(rho_k, rho_g, rho_b_lut)` (`rho_b_lut != 0`):
//!   - `l_hat_at_rho = L_hat(rho_k, rho_g, rho_b_lut)` is opened directly against `lut_comm_root`
//!     (100% uniform in `EF` via `L_hat`'s `b = 1` blinding half!),
//!   - `m_rot_at_rho = (1 - rho_b_lut) * M_rot(rho_k, rho_g) + rho_b_lut * r_mrot` is 100% uniform
//!     in `EF` (with `r_mrot` pre-committed inside `W_1` slots `27..27 + EF::D` in Phase A!),
//!   - `M_rot(rho_k, rho_g) = ∑_g eq(rho_g, g) · f_rot(rot_g)` is authenticated inside Phase C's
//!     Zero-Wire LogUp table `T_priv_rot(t) = ∑_k eq(rho_k, k) · NTT(X^{(2N - t) % 2N})[k]` (`2N`
//!     public entries!) with ZERO extra `v18` rounds and ZERO extra `W_1` Merkle trees!
use super::zero_wire::{
    COL_A_BASE, COL_C0_HI, COL_C0_LO, COL_INV_A, COL_INV_R, COL_IS_WRAP, COL_OUT_CT, COL_R_BASE,
    COL_ROT_HI, COL_ROT_LO, GOLDILOCKS_MODULUS, W1_TABLES, WIRE_TABLE_ROWS, ZeroWireConsts,
    ZeroWireZkMaskProof, backward_matrix_pair_weights, backward_matrix_pair_weights_base,
    batch_invert_ef, build_wire_lift_params, check_goldilocks, eval_deg4_lagrange, f_to_u64,
    mask_logical_vars_deg4, mask_weights_deg4, mask_zk_params, mat_transpose_mul_ext,
    pack_rows_for_lift, u64_to_f,
};
use super::*;
use algebra::{
    AbstractExtensionField, Field, NTTField, matrix_weighted::MatrixPair,
    transformation::AbstractNTT,
};
use helper::{FiatShamirTranscript, Transcript};
use pcs::{
    classical_profile::ProfileParameters,
    matrix_weighted::whir::Parameters as MwWhirParams,
    utils::hash::{Digest512, Hash},
    whir::{
        self, Commitment as WhirCommitment, LiftMultiRootProof, LiftState,
        Parameters as WhirParams, ZkProof, ZkState,
    },
};
use rand::{CryptoRng, Rng};
use serde::{Deserialize, Serialize};
use trace::pbs_trace::PBSTrace;

// W_1 layout (`27 + EF::D <= 32` -> fits inside `W1_TABLES = 2` for both `E_3` (30) and `E_5` (32)!):
const COL_PRIV_B_SHIFT: usize = 24;
const COL_PRIV_M: usize = 25;
const COL_PRIV_BLIND: usize = 26;
const COL_MROT_BLIND_BASE: usize = 27; // 27 .. 27 + EF::D (holds `r_mrot ∈ EF` at idx = 0!)

const NUM_BYTE_PAIRS_LUT: usize = 13; // 23 mod-switch + 2 priv_m range + 1 zero-pad = 26
const NUM_LU_EF_COLS_LUT: usize = NUM_BYTE_PAIRS_LUT + 5; // 13 h_byte + h_bt + h_rot_w/t + h_priv_rot_w/t

/// Public description of a single PBS gate whose LUT polynomial `lut_g[0..N]` is **arbitrary and server-private**.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateLutGate<F> {
    /// Linear combination of public `client_inputs` `(client_input_idx, coeff)`.
    pub pub_input_terms: Vec<(usize, F)>,
    /// Linear combination of server-private primary plaintext inputs `(priv_input_idx, coeff)`.
    pub priv_input_terms: Vec<(usize, F)>,
    /// Linear combination of previous hidden gate outputs `(prev_gate_idx < gate_idx, coeff)`.
    pub wire_terms: Vec<(usize, F)>,
    /// Public additive constant offset on `input_b`.
    pub bias_b: F,
}

/// Public circuit description for Wave-13 Zero-Wire DAG with **arbitrary server-private LUT entries**.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateLutZeroWireProgram<F> {
    pub client_inputs: Vec<(Vec<F>, F)>,
    pub num_private_inputs: usize,
    pub plaintext_modulus: usize,
    pub delta: F,
    pub gates: Vec<PrivateLutGate<F>>,
    pub output_gates: Vec<usize>,
    pub outputs: Vec<(Vec<F>, F)>,
}

/// Server's private witness: arbitrary private LUT polynomial per gate + optional private primary inputs.
#[derive(Clone, Debug)]
pub struct ServerPrivateLutWitness<F> {
    pub private_primary_inputs: Vec<u8>,
    pub private_luts: Vec<Vec<F>>,
}

/// Offline reusable hiding ZK-WHIR commitments to server's arbitrary private LUTs & primary inputs.
pub struct ServerPrivateLutCommitment<F, EF, H>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    num_private_inputs: usize,
    plaintext_modulus: usize,
    num_gates: usize,
    poly_n: usize,
    priv_vars: usize,
    lut_vars: usize,
    primary_params_zk: WhirParams<F, EF>,
    primary_comm: WhirCommitment<H::Output>,
    primary_state: ZkState<F, H>,
    s_m_hat: Vec<F>,
    lut_params_zk: WhirParams<F, EF>,
    lut_comm: WhirCommitment<H::Output>,
    lut_state: ZkState<F, H>,
    l_hat: Vec<F>,
    witness: ServerPrivateLutWitness<F>,
}

impl<F, EF, H> ServerPrivateLutCommitment<F, EF, H>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    pub fn primary_root(&self) -> H::Output {
        self.primary_comm.root
    }

    pub fn lut_root(&self) -> H::Output {
        self.lut_comm.root
    }
}

/// Optional CFS17 degree-3 ZK mask proof for the Phase-B2 bilinear private-LUT sumcheck.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateLutZkMaskProof<F: Field, EF: Field, O> {
    pub mask_comm: WhirCommitment<O>,
    pub mask_sum: EF,
    pub mask_at_rho: EF,
    pub mask_opening: ZkProof<F, EF, O>,
}

/// Phase-B2 bilinear sumcheck + blinded opening authenticating `NTT(H_g) = NTT(X^{-rot_g}) * NTT(LUT_g)`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateLutBilinearProof<F: Field, EF: Field, O> {
    pub zk_mask: Option<PrivateLutZkMaskProof<F, EF, O>>,
    /// `lut_vars + 1` degree-3 round polynomials `[g(0), g(1), g(2), g(3)]`.
    pub sumcheck_rounds: Vec<[EF; 4]>,
    /// Uniform blinded opening `L_hat(rho_k, rho_g, rho_b_lut)` against `lut_comm_root`.
    pub l_hat_at_rho: EF,
    /// Uniform blinded opening `(1 - rho_b_lut) * M_rot(rho_k, rho_g) + rho_b_lut * r_mrot`.
    pub m_rot_at_rho: EF,
    /// Shamir-safe ZK-WHIR opening of `lut_comm_root` at `(rho_k, rho_g, rho_b_lut)`.
    pub lut_opening: ZkProof<F, EF, O>,
}

/// Complete Wave-13 **Zero-Wire Arbitrary Private-LUT** proof (`0` internal wire bytes,
/// arbitrary secret LUT polynomial per gate, and hidden server primary plaintext inputs!).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateLutZeroWireV18Proof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub primary_comm_root: O,
    pub lut_comm_root: O,
    pub v_primary: EF,
    pub primary_opening: ZkProof<F, EF, O>,
    pub w1_comms: Vec<WhirCommitment<O>>,
    pub init_ntt_at_q: Vec<F>,
    pub init_b0_at_q: Vec<F>,
    pub delta_at_q: Vec<F>,
    pub ks_target_at_q: Vec<F>,
    pub bilinear_proof: PrivateLutBilinearProof<F, EF, O>,
    pub wval_comms: Vec<WhirCommitment<O>>,
    pub wlu_comms: Vec<WhirCommitment<O>>,
    pub zk_mask: Option<ZeroWireZkMaskProof<F, EF, O>>,
    pub sumcheck_rounds: Vec<[EF; 5]>,
    pub row_eval_claims: Vec<Vec<EF>>,
    pub wire_opening: LiftMultiRootProof<F, EF, O>,
    pub v18_proof: classical::HypercubeVirtualGkrProof<F, EF, S, B, M, O>,
}

fn primary_comm_vars(num_private_inputs: usize) -> usize {
    num_private_inputs.max(2).next_power_of_two().ilog2().max(2) as usize
}

fn lut_comm_vars(num_gates: usize, n: usize) -> usize {
    (num_gates.next_power_of_two() * n).ilog2() as usize
}

fn zk_whir_params_for<F, EF>(
    role2: &MwWhirParams<F, EF>,
    num_vars: usize,
) -> Result<WhirParams<F, EF>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
{
    let w = role2.whir();
    WhirParams::<F, EF>::new_zk(num_vars, w.blowup, w.queries[0], w.pow_bits)
        .and_then(|p| p.with_beep_samples(w.beep_samples))
        .map_err(convert)
}

fn mask_logical_vars_deg3(n_vars: usize, ext_deg: usize) -> usize {
    let entries = (1 + 3 * n_vars) * ext_deg;
    entries.next_power_of_two().ilog2().max(4) as usize
}

fn mask_weights_deg3<F: Field, EF: AbstractExtensionField<F>>(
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
        let w1 = r + gamma * pow2_nm1;
        let w2 = r2 + gamma * pow2_nm1;
        let w3 = r3 + gamma * pow2_nm1;
        let base = (1 + 3 * i) * EF::D;
        for d in 0..EF::D {
            let basis = EF::monomial(d);
            w[base + d] = w1 * basis;
            w[base + EF::D + d] = w2 * basis;
            w[base + 2 * EF::D + d] = w3 * basis;
        }
    }
    w
}

fn eval_deg3_lagrange<EF: Field>(vals: &[EF; 4], r: EF) -> EF {
    let pts = [
        EF::zero(),
        EF::one(),
        EF::one() + EF::one(),
        EF::one() + EF::one() + EF::one(),
    ];
    let mut res = EF::zero();
    for i in 0..4 {
        let mut num = EF::one();
        let mut den = EF::one();
        for j in 0..4 {
            if i != j {
                num *= r - pts[j];
                den *= pts[i] - pts[j];
            }
        }
        res += vals[i] * num * den.inv();
    }
    res
}

/// Compute `NTT(X^{(2N - rot) % 2N})[0..N]` in HasteBoots's exact negacyclic NTT order.
fn rotation_monomial_ntt<F: NTTField>(n: usize, root: F, rot: usize) -> Vec<F> {
    let m = 2 * n;
    let rotation = (m - (rot % m)) % m;
    let nbits = n.ilog2();
    let pow_u = |mut base: F, mut exp: usize| -> F {
        let mut acc = F::one();
        while exp > 0 {
            if exp & 1 == 1 {
                acc *= base;
            }
            base *= base;
            exp >>= 1;
        }
        acc
    };
    let phase = pow_u(root, rotation);
    (0..n)
        .map(|k| {
            let rev = k.reverse_bits() >> (usize::BITS - nbits);
            pow_u(phase, 2 * rev + 1)
        })
        .collect()
}

/// Compute public `f_rot(t) = ∑_{k=0}^{N-1} eq_k[k] · NTT(X^{(2N - t) % 2N})[k]` for all `t ∈ 0..2N`!
/// Uses symmetry `f_rot(t + N) = -f_rot(t)` so only `N` rotations are computed in parallel.
fn eval_all_priv_rot_table<F: NTTField, EF: AbstractExtensionField<F>>(
    n: usize,
    eq_k: &[EF],
) -> Result<Vec<EF>, Error> {
    let log_n = n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let root = F::get_ntt_table(log_n).map_err(convert)?.root();
    let half: Vec<EF> = (0..n)
        .into_par_iter()
        .map(|t| {
            let ntt_vec = rotation_monomial_ntt(n, root, t);
            let mut acc = EF::zero();
            for (&w, &v) in eq_k.iter().zip(ntt_vec.iter()) {
                acc += w * EF::from_base(v);
            }
            acc
        })
        .collect();
    let mut table = vec![EF::zero(); 2 * n];
    for t in 0..n {
        table[t] = half[t];
        table[n + t] = -half[t];
    }
    Ok(table)
}

/// Offline server preprocessing: commit arbitrary per-gate private LUT polynomials (`NTT(lut_g)`)
/// and optional server-private primary plaintext inputs ONCE offline!
#[allow(clippy::too_many_arguments)]
pub fn preprocess_server_private_luts<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    num_private_inputs: usize,
    plaintext_modulus: usize,
    poly_n: usize,
    witness: ServerPrivateLutWitness<F>,
    rng: &mut R,
) -> Result<ServerPrivateLutCommitment<F, EF, H>, Error>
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
    let num_gates = witness.private_luts.len();
    if num_gates == 0 || !poly_n.is_power_of_two() {
        return Err(error("private_lut requires non-empty gates and power-of-two N"));
    }
    if witness.private_luts.iter().any(|l| l.len() != poly_n) {
        return Err(error("private_lut polynomial length mismatch with N"));
    }
    if witness.private_primary_inputs.len() != num_private_inputs {
        return Err(error("private_lut primary input length mismatch"));
    }
    if num_private_inputs > 0 {
        if !(2..=256).contains(&plaintext_modulus) {
            return Err(error("private_lut plaintext_modulus must be in 2..=256"));
        }
        if witness
            .private_primary_inputs
            .iter()
            .any(|&m| (m as usize) >= plaintext_modulus)
        {
            return Err(error("private_lut primary input >= plaintext_modulus"));
        }
    }

    let role2 = &bundle.roles()[2];
    let priv_vars = primary_comm_vars(num_private_inputs);
    let priv_half = 1usize << priv_vars;
    let mut s_m_hat = vec![F::zero(); 2 * priv_half];
    for (i, &mv) in witness.private_primary_inputs.iter().enumerate() {
        s_m_hat[i] = u64_to_f::<F>(mv as u64);
    }
    for slot in &mut s_m_hat[priv_half..2 * priv_half] {
        *slot = F::random(rng);
    }
    let primary_params_zk = zk_whir_params_for::<F, EF>(role2, priv_vars + 1)?;
    let (primary_comm, primary_state) =
        whir::commit_zk::<F, EF, H, R>(&primary_params_zk, &s_m_hat, rng).map_err(convert)?;

    // Transform all `K` private LUTs to negacyclic NTT form and pad with uniform `b = 1` blinding half!
    let log_n = poly_n.ilog2();
    F::init_ntt_table(log_n).map_err(convert)?;
    let table = F::get_ntt_table(log_n).map_err(convert)?;
    let lut_vars = lut_comm_vars(num_gates, poly_n);
    let lut_half = 1usize << lut_vars;
    let mut l_hat = vec![F::zero(); 2 * lut_half];
    for (g, lut) in witness.private_luts.iter().enumerate() {
        let mut coeffs: Vec<F> = lut.iter().map(|v| v.canonicalized()).collect();
        if coeffs.iter().any(|v| !v.is_zero()) {
            table.transform_slice(&mut coeffs);
        }
        l_hat[g * poly_n..(g + 1) * poly_n].copy_from_slice(&coeffs);
    }
    for slot in &mut l_hat[lut_half..2 * lut_half] {
        *slot = F::random(rng);
    }
    let lut_params_zk = zk_whir_params_for::<F, EF>(role2, lut_vars + 1)?;
    let (lut_comm, lut_state) =
        whir::commit_zk::<F, EF, H, R>(&lut_params_zk, &l_hat, rng).map_err(convert)?;

    Ok(ServerPrivateLutCommitment {
        num_private_inputs,
        plaintext_modulus,
        num_gates,
        poly_n,
        priv_vars,
        lut_vars,
        primary_params_zk,
        primary_comm,
        primary_state,
        s_m_hat,
        lut_params_zk,
        lut_comm,
        lut_state,
        l_hat,
        witness,
    })
}

fn extract_private_lut_dag<F: Field>(
    program: &PrivateLutZeroWireProgram<F>,
    lwe: usize,
) -> Result<(Vec<F>, Vec<Vec<(usize, F)>>), Error> {
    let k = program.gates.len();
    let l = lwe + 1;
    if k == 0
        || program.output_gates.len() != program.outputs.len()
        || program.client_inputs.iter().any(|(a, _)| a.len() != lwe)
        || program.outputs.iter().any(|(a, _)| a.len() != lwe)
    {
        return Err(error("private_lut program dimension mismatch"));
    }
    if program.num_private_inputs > 0 && !(2..=256).contains(&program.plaintext_modulus) {
        return Err(error("private_lut plaintext_modulus must be in 2..=256"));
    }
    let mut b_pub = vec![F::zero(); k * l];
    let mut a_edges: Vec<Vec<(usize, F)>> = vec![Vec::new(); k];
    for (g, gate) in program.gates.iter().enumerate() {
        let base = g * l;
        b_pub[base + lwe] += gate.bias_b;
        for &(i, coeff) in &gate.pub_input_terms {
            let inp = program
                .client_inputs
                .get(i)
                .ok_or_else(|| error("private_lut client_input index out of bounds"))?;
            for j in 0..lwe {
                b_pub[base + j] += coeff * inp.0[j];
            }
            b_pub[base + lwe] += coeff * inp.1;
        }
        for &(pi, _) in &gate.priv_input_terms {
            if pi >= program.num_private_inputs {
                return Err(error("private_lut priv_input index out of bounds"));
            }
        }
        for &(prev, coeff) in &gate.wire_terms {
            if prev >= g {
                return Err(error("private_lut wire DAG cycle or forward reference"));
            }
            a_edges[g].push((prev, coeff));
        }
    }
    Ok((b_pub, a_edges))
}

fn priv_lut_wire_domain_vars(
    k: usize,
    lwe: usize,
    n: usize,
    priv_half: usize,
    zk_mode: bool,
) -> (usize, usize) {
    let l = lwe + 1;
    let m = 2 * n;
    let min_entries = (k * l).max(256).max(m).max(priv_half).max(1024);
    let m_pad = min_entries.next_power_of_two();
    let w_vars = m_pad.ilog2() as usize;
    let dom_vars = w_vars + usize::from(zk_mode);
    (w_vars, dom_vars)
}

/// Compute rank-1 bilinear weights `(w_ntt[lane][0..N], w_init_g[0..k_pad][0..width], w_b0_g[0..k_pad], target_lut)`.
#[allow(clippy::too_many_arguments)]
fn build_private_lut_bilinear_factors<F, EF>(
    k: usize,
    n: usize,
    padded_rounds: usize,
    width: usize,
    mono_query: &[MatrixPair<F>],
    q_fin_gate: &[MatrixPair<F>],
    init_ntt_at_q: &[F],
    init_b0_at_q: &[F],
    eta_lut: &[EF],
) -> Result<(Vec<Vec<F>>, Vec<Vec<EF>>, Vec<EF>, EF), Error>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
{
    let k_pad = k.next_power_of_two();
    let c_vars = (n / width).ilog2() as usize;
    let g_bits = k_pad.ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let total_mono_vars = c_vars + g_bits + r_vars + 1;

    let q_poly = &mono_query[..c_vars];
    let q_gate = &mono_query[c_vars..c_vars + g_bits];
    let q_round = &mono_query[c_vars + g_bits..c_vars + g_bits + r_vars];
    let q_half = &mono_query[total_mono_vars - 1];

    // `w_ntt[lane][0..N]` so `<w_ntt[lane], NTT(H_g)> == PackedTable(NTT(H_g)).evaluate(q_poly)[lane]`.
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

    let mut u_init = mat_transpose_mul_ext(&q_half.one, &eta_lut[..width]);
    for pair in q_round.iter().rev() {
        let mut next = mat_transpose_mul_ext(&pair.zero, &u_init);
        let n1 = mat_transpose_mul_ext(&pair.one, &u_init);
        for lane in 0..width {
            next[lane] += n1[lane];
        }
        u_init = next;
    }
    let w_init_g = backward_matrix_pair_weights::<F, EF>(q_gate, &u_init);

    let mut gamma_b0 = vec![EF::zero(); width];
    gamma_b0[0] = eta_lut[width];
    let w_b0_cells = backward_matrix_pair_weights::<F, EF>(q_fin_gate, &gamma_b0);
    let inv_n = EF::from_base(u64_to_f::<F>(n as u64).inv());
    let w_b0_g: Vec<EF> = w_b0_cells.iter().map(|c| c[0] * inv_n).collect();

    let mut target_lut = EF::zero();
    for lane in 0..width {
        target_lut += eta_lut[lane] * EF::from_base(init_ntt_at_q[lane]);
    }
    target_lut += eta_lut[width] * EF::from_base(init_b0_at_q[0]);

    Ok((w_ntt, w_init_g, w_b0_g, target_lut))
}

#[allow(clippy::too_many_arguments)]
fn build_private_lut_wire_linear_weights<F, EF>(
    program: &PrivateLutZeroWireProgram<F>,
    b_pub: &[F],
    a_edges: &[Vec<(usize, F)>],
    final_acc_b0s: &[F],
    n: usize,
    lwe: usize,
    padded_rounds: usize,
    width: usize,
    m_pad: usize,
    priv_half: usize,
    mono_query: &[MatrixPair<F>],
    ks_ext_query: &[MatrixPair<F>],
    delta_at_q: &[F],
    ks_target_at_q: &[F],
    r_wire: &[EF],
    r_out: EF,
    r_shift: EF,
    rho_prim: &[EF],
    rho_b_prim: EF,
    v_primary: EF,
    rho_g: &[EF],
    rho_b_lut: EF,
    m_rot_at_rho: EF,
    gamma_lin: &[EF], // length 11
    gamma_delta: &[EF],
    gamma_ks: &[EF],
) -> Result<
    (
        Vec<EF>,      // w_out_ct
        Vec<EF>,      // w_in_a
        Vec<EF>,      // w_priv_b_shift
        Vec<EF>,      // w_priv_m
        Vec<EF>,      // w_priv_blind
        Vec<Vec<EF>>, // w_mrot_blind[0..EF::D]
        Vec<Vec<EF>>, // w_val[0..width] (delta rows at j < lwe)
        Vec<Vec<EF>>, // w_val_mrot[0..EF::D] (m_rot EF components at j == lwe)
        EF,           // target_comb
    ),
    Error,
>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
{
    let k = program.gates.len();
    let k_pad = k.next_power_of_two();
    let l = lwe + 1;
    let c_vars = (n / width).ilog2() as usize;
    let g_bits = k_pad.ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    let bias = mono::nand_lut::<F>(n, 1).map_err(convert)?[0];

    let g_wire = gamma_lin[0];
    let g_out = gamma_lin[1];
    let g_ks = gamma_lin[2];
    let g_delta = gamma_lin[3];
    let g_mrot_bind = gamma_lin[4];
    // gamma_lin[5..8] are LogUp global sums (handled in integrand)
    let g_priv_shift = gamma_lin[8];
    let g_prim_bind = gamma_lin[9];
    let _g_unused = gamma_lin[10];

    let mut w_out_ct = vec![EF::zero(); m_pad];
    let mut w_in_a = vec![EF::zero(); m_pad];
    let mut w_priv_b_shift = vec![EF::zero(); m_pad];
    let mut w_priv_m = vec![EF::zero(); m_pad];
    let mut w_priv_blind = vec![EF::zero(); m_pad];
    let mut w_mrot_blind: Vec<Vec<EF>> = (0..EF::D).map(|_| vec![EF::zero(); m_pad]).collect();
    let mut w_val: Vec<Vec<EF>> = (0..width).map(|_| vec![EF::zero(); m_pad]).collect();
    let mut w_val_mrot: Vec<Vec<EF>> = (0..EF::D).map(|_| vec![EF::zero(); m_pad]).collect();
    let mut target_comb = EF::zero();

    // 1. DAG wire routing
    let eq_wire = whir::build_eq_table(r_wire);
    for g in 0..k {
        let base = g * l;
        for j in 0..l {
            let idx = base + j;
            let e = g_wire * eq_wire[idx];
            w_in_a[idx] += e;
            target_comb += e * EF::from_base(b_pub[idx]);
            for &(prev, coeff) in &a_edges[g] {
                w_out_ct[prev * l + j] -= e * EF::from_base(coeff);
            }
        }
        w_priv_b_shift[base + lwe] -= g_wire * eq_wire[base + lwe];
    }

    // 2. Public output binding
    let mut r_pow = g_out;
    for (&og, expected) in program.output_gates.iter().zip(&program.outputs) {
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

    // 3. KS target binding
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

    // 5. Private-LUT `m_rot_at_rho` binding:
    //    `(1 - rho_b_lut) * sum_{g<K} eq(rho_g, g) * W_val_mrot[g*L + lwe] + rho_b_lut * r_mrot == m_rot_at_rho`
    let eq_g = whir::build_eq_table(rho_g);
    let om_rbl = EF::one() - rho_b_lut;
    for g in 0..k {
        let idx = g * l + lwe;
        let coeff = g_mrot_bind * om_rbl * eq_g[g];
        for d in 0..EF::D {
            w_val_mrot[d][idx] += coeff * EF::monomial(d);
        }
    }
    for d in 0..EF::D {
        w_mrot_blind[d][0] += g_mrot_bind * rho_b_lut * EF::monomial(d);
    }
    target_comb += g_mrot_bind * m_rot_at_rho;

    // 6. Private primary-input shift consistency (`target == 0`):
    let mut rs_pow = g_priv_shift;
    for g in 0..k {
        w_priv_b_shift[g * l + lwe] += rs_pow;
        for &(pi, coeff) in &program.gates[g].priv_input_terms {
            w_priv_m[pi] -= rs_pow * EF::from_base(coeff * program.delta);
        }
        rs_pow *= r_shift;
    }

    // 7. Offline primary-input commitment binding (`S_m(rho_prim, rho_b_prim) == v_primary`):
    let eq_p = whir::build_eq_table(rho_prim);
    let om_rbp = EF::one() - rho_b_prim;
    for i in 0..program.num_private_inputs {
        w_priv_m[i] += g_prim_bind * om_rbp * eq_p[i];
    }
    for j in 0..priv_half {
        w_priv_blind[j] += g_prim_bind * rho_b_prim * eq_p[j];
    }
    target_comb += g_prim_bind * v_primary;

    Ok((
        w_out_ct,
        w_in_a,
        w_priv_b_shift,
        w_priv_m,
        w_priv_blind,
        w_mrot_blind,
        w_val,
        w_val_mrot,
        target_comb,
    ))
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn eval_private_lut_integrand<F: Field, EF: AbstractExtensionField<F>>(
    w1: &[EF],      // len = 27 + EF::D
    wval: &[EF],    // len = width + EF::D
    h_byte: &[EF],  // len = 13
    h_bt: EF,
    h_rot_w: EF,
    h_rot_t: EF,
    h_prot_w: EF,
    h_prot_t: EF,
    m_byte: EF,
    m_rot: EF,
    m_prot: EF,
    eq_sc_val: EF,
    one_minus_b: EF,
    t_byte_v: EF,
    mask_byte_v: EF,
    is_a_v: EF,
    is_b_v: EF,
    t_rot_v: EF,
    mask_rot_v: EF,
    t_prot_v: EF,
    mask_prot_v: EF,
    w_out_ct_v: EF,
    w_in_a_v: EF,
    w_priv_b_shift_v: EF,
    w_priv_m_v: EF,
    w_priv_blind_v: EF,
    w_mrot_blind_v: &[EF],
    w_val_v: &[EF],
    w_val_mrot_v: &[EF],
    consts: &ZeroWireConsts<EF>,
    m_ef: EF,
    rot_lo_shift: EF,
    rot_hi_shift: EF,
    c0_hi_shift: EF,
    priv_m_shift: EF,
    alpha_rot: EF,
    alpha_prot: EF,
    zeta_b: EF,
    zeta_r: EF,
    zeta_p: EF,
    betas: &[EF],
    gamma_lu: &[EF; 3],
) -> EF {
    let width = w_val_v.len();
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

    let z_a = c1020
        - (w1[COL_A_BASE + 4] + w1[COL_A_BASE + 5] + w1[COL_A_BASE + 6] + w1[COL_A_BASE + 7]);
    let z_r = c1020
        - (w1[COL_R_BASE + 4] + w1[COL_R_BASE + 5] + w1[COL_R_BASE + 6] + w1[COL_R_BASE + 7]);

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

    let byte_exprs: [EF; 26] = [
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
        w1[COL_PRIV_M],
        w1[COL_PRIV_M] + priv_m_shift,
        EF::zero(),
    ];
    for p in 0..NUM_BYTE_PAIRS_LUT {
        let d0 = zeta_b - byte_exprs[2 * p];
        let d1 = zeta_b - byte_exprs[2 * p + 1];
        acc_zero += betas[6 + p] * (h_byte[p] * d0 * d1 - (d0 + d1));
    }
    let b_off = 6 + NUM_BYTE_PAIRS_LUT;
    acc_zero += betas[b_off] * (h_bt * (zeta_b - t_byte_v) - mask_byte_v * m_byte);

    // T_rot lookup for `delta_rows` at `j < lwe`:
    let mut f_rot = rot;
    let mut ap = alpha_rot;
    for l in 0..width {
        f_rot += ap * wval[l];
        ap *= alpha_rot;
    }
    acc_zero += betas[b_off + 1] * (h_rot_w * (zeta_r - f_rot) - is_a_v);
    acc_zero += betas[b_off + 2] * (h_rot_t * (zeta_r - t_rot_v) - mask_rot_v * m_rot);

    // T_priv_rot lookup for `f_rot(rot)` (`EF` decomposed into `EF::D` base cols `wval[width..width+D]`) at `j == lwe`:
    let mut f_prot = rot;
    let mut a_p = alpha_prot;
    for d in 0..EF::D {
        f_prot += a_p * wval[width + d];
        a_p *= alpha_prot;
    }
    acc_zero += betas[b_off + 3] * (h_prot_w * (zeta_p - f_prot) - is_b_v);
    acc_zero += betas[b_off + 4] * (h_prot_t * (zeta_p - t_prot_v) - mask_prot_v * m_prot);

    let mut lin = w_out_ct_v * w1[COL_OUT_CT]
        + w_in_a_v * (a_lo + c2_32 * a_hi)
        + w_priv_b_shift_v * w1[COL_PRIV_B_SHIFT]
        + w_priv_m_v * w1[COL_PRIV_M]
        + w_priv_blind_v * w1[COL_PRIV_BLIND];
    for d in 0..EF::D {
        lin += w_mrot_blind_v[d] * w1[COL_MROT_BLIND_BASE + d];
        lin += w_val_mrot_v[d] * wval[width + d];
    }
    for l in 0..width {
        lin += w_val_v[l] * wval[l];
    }

    let mut h_byte_sum = EF::zero();
    for p in 0..NUM_BYTE_PAIRS_LUT {
        h_byte_sum += h_byte[p];
    }
    let lu_sums = gamma_lu[0] * (h_byte_sum - h_bt)
        + gamma_lu[1] * (h_rot_w - h_rot_t)
        + gamma_lu[2] * (h_prot_w - h_prot_t);

    eq_sc_val * acc_zero + lin + one_minus_b * lu_sums
}

/// Prove a Wave-13 Zero-Wire DAG with **arbitrary server-private LUT polynomials** & primary inputs!
#[allow(clippy::too_many_arguments)]
pub fn prove_private_lut_v18_zero_wire_from_streamed<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    program: &PrivateLutZeroWireProgram<F>,
    server_comm: &ServerPrivateLutCommitment<F, EF, H>,
    gate_outputs: Vec<(Vec<F>, F)>,
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrivateLutZeroWireV18Proof<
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
        return Err(error("private_lut zero-wire profile or hash suite mismatch"));
    }
    let cfg = &setup.inner_ref().verifier().config;
    let lwe = cfg.lwe;
    let n = cfg.n;
    let m = 2 * n;
    let l = lwe + 1;
    let k = program.gates.len();
    let k_pad = k.next_power_of_two();
    let role0 = &bundle.roles()[0];
    let role2 = &bundle.roles()[2];
    let width = role0.width();
    let zk_mode = <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::is_zk_blinding(role0);
    let acc_shape = acc::Shape::new(n, lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();

    let w1_cols = COL_MROT_BLIND_BASE + EF::D;
    if w1_cols > W1_TABLES * WIRE_TABLE_ROWS {
        return Err(error("private_lut W_1 columns exceed W1_TABLES capacity"));
    }
    if server_comm.num_gates != k
        || server_comm.poly_n != n
        || server_comm.num_private_inputs != program.num_private_inputs
        || (program.num_private_inputs > 0
            && server_comm.plaintext_modulus != program.plaintext_modulus)
    {
        return Err(error("server_comm metadata mismatch with PrivateLutZeroWireProgram"));
    }

    let (b_pub, a_edges) = extract_private_lut_dag(program, lwe)?;
    let priv_vars = server_comm.priv_vars;
    let priv_half = 1usize << priv_vars;
    let (w_vars, dom_vars) = priv_lut_wire_domain_vars(k, lwe, n, priv_half, zk_mode);
    let m_pad = 1usize << w_vars;
    let dom_len = 1usize << dom_vars;
    let wire_lp = build_wire_lift_params::<F, EF>(role0, dom_vars, zk_mode)?;

    if gate_outputs.len() != k || gate_outputs.iter().any(|(a, _)| a.len() != lwe) {
        return Err(error("private_lut gate_outputs dimension mismatch"));
    }
    for (&og, expected_out) in program.output_gates.iter().zip(&program.outputs) {
        if og >= k || gate_outputs[og] != *expected_out {
            return Err(error("private_lut public output mismatch"));
        }
    }

    let mut stmts = Vec::with_capacity(k);
    let mut in_ct = vec![F::zero(); k * l];
    let mut out_ct_flat = vec![F::zero(); k * l];
    let mut priv_b_shifts = vec![F::zero(); k];
    for g in 0..k {
        let base = g * l;
        for j in 0..lwe {
            out_ct_flat[base + j] = gate_outputs[g].0[j].canonicalized();
        }
        out_ct_flat[base + lwe] = gate_outputs[g].1.canonicalized();

        let mut p_shift = F::zero();
        for &(pi, coeff) in &program.gates[g].priv_input_terms {
            let m_f = u64_to_f::<F>(server_comm.witness.private_primary_inputs[pi] as u64);
            p_shift += coeff * program.delta * m_f;
        }
        priv_b_shifts[g] = p_shift.canonicalized();

        for j in 0..l {
            let mut val = b_pub[base + j];
            for &(prev, coeff) in &a_edges[g] {
                val += coeff * out_ct_flat[prev * l + j];
            }
            if j == lwe {
                val += p_shift;
            }
            in_ct[base + j] = val.canonicalized();
        }
        stmts.push(GeneralPbsStatement {
            input_a: in_ct[base..base + lwe].to_vec(),
            input_b: in_ct[base + lwe],
            lut: server_comm.witness.private_luts[g].clone(),
            output_a: out_ct_flat[base..base + lwe].to_vec(),
            output_b: out_ct_flat[base + lwe],
        });
    }

    // Phase A: Build `W_1` (`27 + EF::D <= 32` cols -> `W1_TABLES = 2` LiftWHIR trees!).
    let r_mrot = if zk_mode { EF::random(rng) } else { EF::zero() };
    let mut w1_rows: Vec<Vec<F>> = (0..w1_cols).map(|_| vec![F::zero(); dom_len]).collect();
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
    for g in 0..k {
        w1_rows[COL_PRIV_B_SHIFT][g * l + lwe] = priv_b_shifts[g];
    }
    for (i, &mv) in server_comm.witness.private_primary_inputs.iter().enumerate() {
        w1_rows[COL_PRIV_M][i] = u8_f[mv as usize];
    }
    for j in 0..priv_half {
        w1_rows[COL_PRIV_BLIND][j] = server_comm.s_m_hat[priv_half + j];
    }
    for d in 0..EF::D {
        w1_rows[COL_MROT_BLIND_BASE + d][0] = r_mrot.as_base_slice()[d];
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

    let primary_comm_root = server_comm.primary_root();
    let lut_comm_root = server_comm.lut_root();
    let mut trans = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    trans.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    trans.append_message(
        b"HasteBoots Wave-13 Private-LUT Zero-Wire v18",
        &(
            profile_id,
            H::SUITE_ID,
            k as u64,
            lwe as u64,
            n as u64,
            zk_mode,
            &primary_comm_root,
            &lut_comm_root,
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
        b"HasteBoots Wave-13 Private-LUT v18 overrides",
        &(&init_ntt_at_q, &init_b0_at_q, &delta_at_q, &ks_target_at_q),
    );

    // Fork extension-field transcript BEFORE Phase B2!
    let mut ext_seed = [0u8; 64];
    trans.get_challenge_bytes(b"HasteBoots Wave-13 Private-LUT ext seed", &mut ext_seed);
    let mut ext_trans = Transcript::<EF>::new_direct_extension::<F>();
    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT ext bind",
        &ext_seed.as_slice(),
    );

    // Phase B2: Bilinear Degree-3 Sumcheck over `(k, g, b)` (`lut_vars + 1` rounds, ~5 ms)!
    let eta_lut: Vec<EF> = (0..width + 1)
        .map(|_| ext_trans.get_challenge(b"priv-lut eta"))
        .collect();
    let (w_ntt, w_init_g, w_b0_g, target_lut) = build_private_lut_bilinear_factors::<F, EF>(
        k,
        n,
        padded_rounds,
        width,
        &mono_query,
        &q_fin_gate,
        &init_ntt_at_q,
        &init_b0_at_q,
        &eta_lut,
    )?;

    let lut_vars = server_comm.lut_vars;
    let lut_half = 1usize << lut_vars;
    let lut_dom_vars = lut_vars + 1;
    let lut_dom_len = 2 * lut_half;
    let log_n = n.ilog2() as usize;
    let g_bits = k_pad.ilog2() as usize;

    let mut cur_wpub = vec![EF::zero(); lut_dom_len];
    for g in 0..k {
        let base = g * n;
        let wb0 = w_b0_g[g];
        for kk in 0..n {
            let mut acc = wb0;
            for lane in 0..width {
                acc += w_init_g[g][lane] * EF::from_base(w_ntt[lane][kk]);
            }
            cur_wpub[base + kk] = acc;
        }
    }
    F::init_ntt_table(log_n as u32).map_err(convert)?;
    let ntt_root = F::get_ntt_table(log_n as u32).map_err(convert)?.root();
    let mut cur_mrot = vec![EF::zero(); lut_dom_len];
    for g in 0..k {
        let rot = rots_usize[g * l + lwe];
        let mono_ntt = rotation_monomial_ntt(n, ntt_root, rot);
        for kk in 0..n {
            cur_mrot[g * n + kk] = EF::from_base(mono_ntt[kk]);
        }
    }
    // `b = 1` half of `cur_mrot` is constant `r_mrot` so `M_rot_ext(rho_k, rho_g, 1) == r_mrot`!
    for slot in &mut cur_mrot[lut_half..lut_dom_len] {
        *slot = r_mrot;
    }
    let mut cur_lhat: Vec<EF> = server_comm
        .l_hat
        .iter()
        .map(|&v| EF::from_base(v))
        .collect();

    // Optional CFS17 degree-3 ZK mask for Phase B2 sumcheck:
    let mut lut_mask_state: Option<(
        WhirParams<F, EF>,
        ZkState<F, H>,
        WhirCommitment<H::Output>,
        EF,
        Vec<[EF; 3]>,
        EF,
    )> = None;
    let lut_claimed_sum = if zk_mode {
        let m_vars = mask_logical_vars_deg3(lut_dom_vars, EF::D);
        let mask_params = zk_whir_params_for::<F, EF>(role2, m_vars)?;
        let c0 = EF::random(rng);
        let mut mask_coeffs: Vec<[EF; 3]> = Vec::with_capacity(lut_dom_vars);
        for _ in 0..lut_dom_vars {
            mask_coeffs.push([EF::random(rng), EF::random(rng), EF::random(rng)]);
        }
        let mut mask_flat = vec![F::zero(); 1usize << m_vars];
        for d in 0..EF::D {
            mask_flat[d] = c0.as_base_slice()[d];
        }
        for (i, cs) in mask_coeffs.iter().enumerate() {
            let base = (1 + 3 * i) * EF::D;
            for k_deg in 0..3 {
                for d in 0..EF::D {
                    mask_flat[base + k_deg * EF::D + d] = cs[k_deg].as_base_slice()[d];
                }
            }
        }
        let (mask_comm, mask_st) =
            whir::commit_zk::<F, EF, H, R>(&mask_params, &mask_flat, rng).map_err(convert)?;
        let mut pow2_n = EF::one();
        for _ in 0..lut_dom_vars {
            pow2_n += pow2_n;
        }
        let mut pow2_nm1 = EF::one();
        for _ in 1..lut_dom_vars {
            pow2_nm1 += pow2_nm1;
        }
        let mut mask_sum = c0 * pow2_n;
        for cs in &mask_coeffs {
            mask_sum += (cs[0] + cs[1] + cs[2]) * pow2_nm1;
        }
        ext_trans.append_message(
            b"HasteBoots Wave-13 Private-LUT bilinear ZK mask",
            &(&mask_comm, &mask_sum),
        );
        lut_mask_state = Some((mask_params, mask_st, mask_comm, c0, mask_coeffs, mask_sum));
        target_lut + mask_sum
    } else {
        target_lut
    };

    let pts4 = [
        EF::zero(),
        EF::one(),
        EF::one() + EF::one(),
        EF::one() + EF::one() + EF::one(),
    ];
    let mut lut_sc_rounds = Vec::with_capacity(lut_dom_vars);
    let mut rho_lut = Vec::with_capacity(lut_dom_vars);
    let mut lmask_prefix = lut_mask_state.as_ref().map_or(EF::zero(), |s| s.3);
    let mut lmask_rem = lut_mask_state.as_ref().map_or(EF::zero(), |s| {
        s.4.iter()
            .fold(EF::zero(), |acc, cs| acc + cs[0] + cs[1] + cs[2])
    });

    let mut cur_lut_len = lut_dom_len;
    for round in 0..lut_dom_vars {
        let half = cur_lut_len / 2;
        let mut revals = (0..half)
            .into_par_iter()
            .fold(
                || [EF::zero(); 4],
                |mut acc, i| {
                    let i0 = 2 * i;
                    let i1 = i0 + 1;
                    let mut wv = cur_wpub[i0];
                    let wd = cur_wpub[i1] - wv;
                    let mut mv = cur_mrot[i0];
                    let md = cur_mrot[i1] - mv;
                    let mut lv = cur_lhat[i0];
                    let ld = cur_lhat[i1] - lv;
                    for t_idx in 0..4 {
                        acc[t_idx] += wv * mv * lv;
                        if t_idx < 3 {
                            wv += wd;
                            mv += md;
                            lv += ld;
                        }
                    }
                    acc
                },
            )
            .reduce(
                || [EF::zero(); 4],
                |mut a, b| {
                    for j in 0..4 {
                        a[j] += b[j];
                    }
                    a
                },
            );

        if let Some((_, _, _, _, ref mask_coeffs, _)) = lut_mask_state {
            let cs = mask_coeffs[round];
            lmask_rem -= cs[0] + cs[1] + cs[2];
            let rem_vars = lut_dom_vars - 1 - round;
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
                lmask_rem * pow2_rem_m1
            };
            for (t_idx, &t) in pts4.iter().enumerate() {
                let t2 = t * t;
                let t3 = t2 * t;
                let g_t = lmask_prefix + cs[0] * t + cs[1] * t2 + cs[2] * t3;
                revals[t_idx] += g_t * pow2_rem + suffix_const;
            }
        }

        if round == 0 && revals[0] + revals[1] != lut_claimed_sum {
            return Err(error("private_lut bilinear sumcheck initial sum mismatch"));
        }
        ext_trans.append_message(b"priv-lut sc round", &revals);
        let mut r = ext_trans.get_challenge(b"priv-lut sc r");
        if round + 1 == lut_dom_vars && r.is_zero() {
            r = EF::one();
        }
        lut_sc_rounds.push(revals);
        rho_lut.push(r);

        if let Some((_, _, _, _, ref mask_coeffs, _)) = lut_mask_state {
            let cs = mask_coeffs[round];
            let r2 = r * r;
            let r3 = r2 * r;
            lmask_prefix += cs[0] * r + cs[1] * r2 + cs[2] * r3;
        }
        let fold_ef = |v: &mut Vec<EF>| {
            let next: Vec<EF> = (0..half)
                .map(|i| v[2 * i] + r * (v[2 * i + 1] - v[2 * i]))
                .collect();
            *v = next;
        };
        fold_ef(&mut cur_wpub);
        fold_ef(&mut cur_mrot);
        fold_ef(&mut cur_lhat);
        cur_lut_len = half;
    }

    let l_hat_at_rho = cur_lhat[0];
    let m_rot_at_rho = cur_mrot[0];
    let rho_k = &rho_lut[..log_n];
    let rho_g = &rho_lut[log_n..log_n + g_bits];
    let rho_b_lut = rho_lut[lut_vars];

    let lut_zk_mask = if let Some((mask_params, mask_st, mask_comm, _, _, mask_sum)) = lut_mask_state
    {
        let mask_at_rho = lmask_prefix;
        ext_trans.append_message(b"priv-lut mask_at_rho", &mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"priv-lut gamma_mask");
        let mw =
            mask_weights_deg3::<F, EF>(&rho_lut, gamma_mask, mask_logical_vars_deg3(lut_dom_vars, EF::D));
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
        Some(PrivateLutZkMaskProof {
            mask_comm,
            mask_sum,
            mask_at_rho,
            mask_opening,
        })
    } else {
        None
    };

    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT bilinear evals",
        &(&l_hat_at_rho, &m_rot_at_rho),
    );
    let eq_lut_full = whir::build_eq_table(&rho_lut);
    let lut_opening = whir::prove_zk::<F, EF, H, R>(
        &server_comm.lut_params_zk,
        &mut ext_trans,
        &server_comm.lut_state,
        &eq_lut_full,
        l_hat_at_rho,
        rng,
    )
    .map_err(convert)?;

    let bilinear_proof = PrivateLutBilinearProof {
        zk_mask: lut_zk_mask,
        sumcheck_rounds: lut_sc_rounds,
        l_hat_at_rho,
        m_rot_at_rho,
        lut_opening,
    };

    // Phase C: Build `T_rot` (`M` rows) & `T_priv_rot` (`M` rows from `rho_k`!) and `W_val`!
    let c_vars = (n / width).ilog2() as usize;
    let q_poly = &mono_query[..c_vars];
    let delta_rows_table = mono::eval_all_delta_rows::<F>(n, width, q_poly).map_err(convert)?;
    let eq_k = whir::build_eq_table(rho_k);
    let priv_rot_table = eval_all_priv_rot_table::<F, EF>(n, &eq_k)?;

    let wval_cols = width + EF::D;
    let mut wval_rows: Vec<Vec<F>> = (0..wval_cols).map(|_| vec![F::zero(); dom_len]).collect();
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
        let fv = priv_rot_table[rots_usize[b_idx]];
        for d in 0..EF::D {
            wval_rows[width + d][b_idx] = fv.as_base_slice()[d];
        }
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
    ext_trans.append_message(b"HasteBoots Wave-13 Private-LUT W_val comms", &wval_comms);

    let alpha_rot = ext_trans.get_challenge(b"priv-lut alpha_rot");
    let alpha_prot = ext_trans.get_challenge(b"priv-lut alpha_prot");
    let zeta_b = ext_trans.get_challenge(b"priv-lut zeta_b");
    let zeta_r = ext_trans.get_challenge(b"priv-lut zeta_r");
    let zeta_p = ext_trans.get_challenge(b"priv-lut zeta_p");

    let mut t_rot_ef = vec![EF::zero(); m_pad];
    let mut t_prot_ef = vec![EF::zero(); m_pad];
    for t in 0..m {
        let mut vr = EF::from_base(u64_to_f::<F>(t as u64));
        let mut ap = alpha_rot;
        for lane in 0..width {
            vr += ap * EF::from_base(delta_rows_table[t][lane]);
            ap *= alpha_rot;
        }
        t_rot_ef[t] = vr;

        let mut vp = EF::from_base(u64_to_f::<F>(t as u64));
        let mut a_p = alpha_prot;
        for d in 0..EF::D {
            vp += a_p * EF::from_base(priv_rot_table[t].as_base_slice()[d]);
            a_p *= alpha_prot;
        }
        t_prot_ef[t] = vp;
    }

    let rot_lo_bound = m.min(256);
    let rot_lo_shift_u = 256 - rot_lo_bound;
    let rot_hi_bound = m.div_ceil(256);
    let rot_hi_shift_u = 256 - rot_hi_bound;
    let c0_hi_bound = (m + 2).div_ceil(256);
    let c0_hi_shift_u = 256 - c0_hi_bound;
    let priv_m_shift_u = if program.num_private_inputs > 0 {
        256 - program.plaintext_modulus
    } else {
        0
    };

    let rot_lo_shift = EF::from_base(u64_to_f::<F>(rot_lo_shift_u as u64));
    let rot_hi_shift = EF::from_base(u64_to_f::<F>(rot_hi_shift_u as u64));
    let c0_hi_shift = EF::from_base(u64_to_f::<F>(c0_hi_shift_u as u64));
    let priv_m_shift = EF::from_base(u64_to_f::<F>(priv_m_shift_u as u64));

    let mut m_byte_cnt = vec![0u64; 256];
    let mut m_rot_cnt = vec![0u64; m];
    let mut m_prot_cnt = vec![0u64; m];

    let mut h_byte_ef: Vec<Vec<EF>> = (0..NUM_BYTE_PAIRS_LUT)
        .map(|_| vec![EF::zero(); dom_len])
        .collect();
    let mut h_bt_ef = vec![EF::zero(); dom_len];
    let mut h_rot_w_ef = vec![EF::zero(); dom_len];
    let mut h_rot_t_ef = vec![EF::zero(); dom_len];
    let mut h_prot_w_ef = vec![EF::zero(); dom_len];
    let mut h_prot_t_ef = vec![EF::zero(); dom_len];
    let mut m_byte_col = vec![F::zero(); dom_len];
    let mut m_rot_col = vec![F::zero(); dom_len];
    let mut m_prot_col = vec![F::zero(); dom_len];

    let zb_den: Vec<EF> = (0..256).map(|b| zeta_b - EF::from_base(u8_f[b])).collect();
    let inv_zb = batch_invert_ef(&zb_den);
    let zr_den: Vec<EF> = (0..m).map(|t| zeta_r - t_rot_ef[t]).collect();
    let inv_t_rot = batch_invert_ef(&zr_den);
    let zp_den: Vec<EF> = (0..m).map(|t| zeta_p - t_prot_ef[t]).collect();
    let inv_t_prot = batch_invert_ef(&zp_den);

    for idx in 0..m_pad {
        let mut bytes26 = [0usize; 26];
        for b in 0..8 {
            bytes26[b] = f_to_u64(w1_rows[COL_A_BASE + b][idx])? as usize;
            bytes26[8 + b] = f_to_u64(w1_rows[COL_R_BASE + b][idx])? as usize;
        }
        let r_lo = f_to_u64(w1_rows[COL_ROT_LO][idx])? as usize;
        let r_hi = f_to_u64(w1_rows[COL_ROT_HI][idx])? as usize;
        let c_lo = f_to_u64(w1_rows[COL_C0_LO][idx])? as usize;
        let c_hi = f_to_u64(w1_rows[COL_C0_HI][idx])? as usize;
        let pm = f_to_u64(w1_rows[COL_PRIV_M][idx])? as usize;
        bytes26[16] = r_lo;
        bytes26[17] = r_lo + rot_lo_shift_u;
        bytes26[18] = c_lo;
        bytes26[19] = r_hi;
        bytes26[20] = r_hi + rot_hi_shift_u;
        bytes26[21] = c_hi;
        bytes26[22] = c_hi + c0_hi_shift_u;
        bytes26[23] = pm;
        bytes26[24] = pm + priv_m_shift_u;
        bytes26[25] = 0;

        for p in 0..NUM_BYTE_PAIRS_LUT {
            let b0 = bytes26[2 * p];
            let b1 = bytes26[2 * p + 1];
            m_byte_cnt[b0] += 1;
            m_byte_cnt[b1] += 1;
            h_byte_ef[p][idx] = inv_zb[b0] + inv_zb[b1];
        }
    }
    for b in 0..256 {
        m_byte_col[b] = u64_to_f::<F>(m_byte_cnt[b]);
        h_bt_ef[b] = EF::from_base(m_byte_col[b]) * inv_zb[b];
    }

    let mut is_a_vec = vec![F::zero(); m_pad];
    let mut is_b_vec = vec![F::zero(); m_pad];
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
        let rot = rots_usize[b_idx];
        m_prot_cnt[rot] += 1;
        h_prot_w_ef[b_idx] = inv_t_prot[rot];
    }
    for t in 0..m {
        m_rot_col[t] = u64_to_f::<F>(m_rot_cnt[t]);
        h_rot_t_ef[t] = EF::from_base(m_rot_col[t]) * inv_t_rot[t];
        m_prot_col[t] = u64_to_f::<F>(m_prot_cnt[t]);
        h_prot_t_ef[t] = EF::from_base(m_prot_col[t]) * inv_t_prot[t];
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
            &mut h_prot_w_ef,
            &mut h_prot_t_ef,
        ] {
            for slot in &mut v[m_pad..dom_len] {
                *slot = EF::random(rng);
            }
        }
        for v in [&mut m_byte_col, &mut m_rot_col, &mut m_prot_col] {
            for slot in &mut v[m_pad..dom_len] {
                *slot = F::random(rng);
            }
        }
    }

    let mut wlu_rows: Vec<Vec<F>> = Vec::with_capacity(NUM_LU_EF_COLS_LUT * EF::D + 3);
    let lu_ef_slices: Vec<&[EF]> = h_byte_ef
        .iter()
        .map(Vec::as_slice)
        .chain([
            h_bt_ef.as_slice(),
            h_rot_w_ef.as_slice(),
            h_rot_t_ef.as_slice(),
            h_prot_w_ef.as_slice(),
            h_prot_t_ef.as_slice(),
        ])
        .collect();
    for ef_col in &lu_ef_slices {
        for d in 0..EF::D {
            wlu_rows.push(ef_col.iter().map(|v| v.as_base_slice()[d]).collect());
        }
    }
    wlu_rows.push(m_byte_col.clone());
    wlu_rows.push(m_rot_col.clone());
    wlu_rows.push(m_prot_col.clone());

    let wlu_packed = pack_rows_for_lift(&wlu_rows, dom_len, m_pad, zk_mode, rng);
    let (wlu_comms, wlu_states) =
        whir::lift_commit_group_with_rng::<F, EF, H, R>(&wire_lp, wlu_packed, Some(rng))
            .map_err(convert)?;
    ext_trans.append_message(b"HasteBoots Wave-13 Private-LUT W_lu comms", &wlu_comms);

    // Open offline `primary_comm_root` at `(rho_prim, rho_b_prim)` (`rho_b_prim != 0`)!
    let rho_prim: Vec<EF> = (0..priv_vars)
        .map(|_| ext_trans.get_challenge(b"priv-lut rho_prim"))
        .collect();
    let mut rho_b_prim = ext_trans.get_challenge(b"priv-lut rho_b_prim");
    if rho_b_prim.is_zero() {
        rho_b_prim = EF::one();
    }
    let mut rho_prim_full = rho_prim.clone();
    rho_prim_full.push(rho_b_prim);
    let eq_prim_full = whir::build_eq_table(&rho_prim_full);
    let mut v_primary = EF::zero();
    for (&sv, &w) in server_comm.s_m_hat.iter().zip(eq_prim_full.iter()) {
        v_primary += w * EF::from_base(sv);
    }
    ext_trans.append_message(b"HasteBoots Wave-13 Private-LUT v_primary", &v_primary);
    let primary_opening = whir::prove_zk::<F, EF, H, R>(
        &server_comm.primary_params_zk,
        &mut ext_trans,
        &server_comm.primary_state,
        &eq_prim_full,
        v_primary,
        rng,
    )
    .map_err(convert)?;

    // Sample Zero-Wire degree-4 sumcheck challenges!
    let r_sc: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-lut r_sc"))
        .collect();
    let r_wire: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-lut r_wire"))
        .collect();
    let r_out = ext_trans.get_challenge(b"priv-lut r_out");
    let r_shift = ext_trans.get_challenge(b"priv-lut r_shift");
    let betas: Vec<EF> = (0..(6 + NUM_BYTE_PAIRS_LUT + 5))
        .map(|_| ext_trans.get_challenge(b"priv-lut beta"))
        .collect();
    let gamma_lin: Vec<EF> = (0..11)
        .map(|_| ext_trans.get_challenge(b"priv-lut gamma_lin"))
        .collect();
    let gamma_delta: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-lut gamma_delta"))
        .collect();
    let gamma_ks: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-lut gamma_ks"))
        .collect();
    let gamma_lu = [gamma_lin[5], gamma_lin[6], gamma_lin[7]];

    let (
        w_out_ct_lo,
        w_in_a_lo,
        w_priv_b_shift_lo,
        w_priv_m_lo,
        w_priv_blind_lo,
        w_mrot_blind_lo,
        w_val_lo,
        w_val_mrot_lo,
        target_comb,
    ) = build_private_lut_wire_linear_weights::<F, EF>(
        program,
        &b_pub,
        &a_edges,
        &v18_payload.final_acc_b0s,
        n,
        lwe,
        padded_rounds,
        width,
        m_pad,
        priv_half,
        &mono_query,
        &ks_ext_query,
        &delta_at_q,
        &ks_target_at_q,
        &r_wire,
        r_out,
        r_shift,
        &rho_prim,
        rho_b_prim,
        v_primary,
        rho_g,
        rho_b_lut,
        m_rot_at_rho,
        &gamma_lin,
        &gamma_delta,
        &gamma_ks,
    )?;

    // Optional CFS17 degree-4 ZK mask for Phase-C sumcheck!
    let mut zk_mask_state: Option<(
        WhirParams<F, EF>,
        ZkState<F, H>,
        WhirCommitment<H::Output>,
        EF,
        Vec<[EF; 4]>,
        EF,
    )> = None;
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
            b"HasteBoots Wave-13 Private-LUT ZK mask",
            &(&mask_comm, &mask_sum),
        );
        zk_mask_state = Some((mask_params, mask_st, mask_comm, c0, mask_coeffs, mask_sum));
        target_comb + mask_sum
    } else {
        target_comb
    };

    let pad_ef = |src: &[EF]| -> Vec<EF> {
        let mut v = vec![EF::zero(); dom_len];
        v[..src.len()].copy_from_slice(src);
        v
    };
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
    let mut cur_h_prot_w = h_prot_w_ef;
    let mut cur_h_prot_t = h_prot_t_ef;
    let mut cur_m_byte: Vec<EF> = m_byte_col.iter().map(|&v| EF::from_base(v)).collect();
    let mut cur_m_rot: Vec<EF> = m_rot_col.iter().map(|&v| EF::from_base(v)).collect();
    let mut cur_m_prot: Vec<EF> = m_prot_col.iter().map(|&v| EF::from_base(v)).collect();

    let eq_sc_lo = whir::build_eq_table(&r_sc);
    let mut cur_eq_sc = pad_ef(&eq_sc_lo);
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
    for idx in 0..m_pad {
        cur_is_a[idx] = EF::from_base(is_a_vec[idx]);
        cur_is_b[idx] = EF::from_base(is_b_vec[idx]);
    }
    let mut cur_t_rot = pad_ef(&t_rot_ef);
    let mut cur_mask_rot = vec![EF::zero(); dom_len];
    for idx in 0..m {
        cur_mask_rot[idx] = EF::one();
    }
    let mut cur_t_prot = pad_ef(&t_prot_ef);
    let mut cur_mask_prot = vec![EF::zero(); dom_len];
    for idx in 0..m {
        cur_mask_prot[idx] = EF::one();
    }
    let mut cur_w_out_ct = pad_ef(&w_out_ct_lo);
    let mut cur_w_in_a = pad_ef(&w_in_a_lo);
    let mut cur_w_priv_b_shift = pad_ef(&w_priv_b_shift_lo);
    let mut cur_w_priv_m = pad_ef(&w_priv_m_lo);
    let mut cur_w_priv_blind = pad_ef(&w_priv_blind_lo);
    let mut cur_w_mrot_blind: Vec<Vec<EF>> = w_mrot_blind_lo.iter().map(|s| pad_ef(s)).collect();
    let mut cur_w_val: Vec<Vec<EF>> = w_val_lo.iter().map(|s| pad_ef(s)).collect();
    let mut cur_w_val_mrot: Vec<Vec<EF>> = w_val_mrot_lo.iter().map(|s| pad_ef(s)).collect();

    let consts = ZeroWireConsts::<EF>::new::<F>();
    let m_ef = EF::from_base(u64_to_f::<F>(m as u64));
    let mut sumcheck_rounds = Vec::with_capacity(dom_vars);
    let mut rho_sc = Vec::with_capacity(dom_vars);
    let mut mask_prefix_acc = zk_mask_state.as_ref().map_or(EF::zero(), |s| s.3);
    let mut mask_rem_sum = zk_mask_state.as_ref().map_or(EF::zero(), |s| {
        s.4.iter()
            .fold(EF::zero(), |acc, cs| acc + cs[0] + cs[1] + cs[2] + cs[3])
    });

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
                        vec![EF::zero(); w1_cols],
                        vec![EF::zero(); w1_cols],
                        vec![EF::zero(); wval_cols],
                        vec![EF::zero(); wval_cols],
                        [EF::zero(); NUM_BYTE_PAIRS_LUT],
                        [EF::zero(); NUM_BYTE_PAIRS_LUT],
                        vec![EF::zero(); EF::D],
                        vec![EF::zero(); EF::D],
                        vec![EF::zero(); width],
                        vec![EF::zero(); width],
                        vec![EF::zero(); EF::D],
                        vec![EF::zero(); EF::D],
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
                    mut w_mb_pt,
                    mut w_mb_dv,
                    mut w_val_pt,
                    mut w_val_dv,
                    mut w_vm_pt,
                    mut w_vm_dv,
                ),
                 i| {
                    let i0 = 2 * i;
                    let i1 = i0 + 1;
                    for c in 0..w1_cols {
                        let v0 = cur_w1[c][i0];
                        w1_pt[c] = v0;
                        w1_dv[c] = cur_w1[c][i1] - v0;
                    }
                    for c in 0..wval_cols {
                        let v0 = cur_wval[c][i0];
                        wval_pt[c] = v0;
                        wval_dv[c] = cur_wval[c][i1] - v0;
                    }
                    for p in 0..NUM_BYTE_PAIRS_LUT {
                        let v0 = cur_h_byte[p][i0];
                        hb_pt[p] = v0;
                        hb_dv[p] = cur_h_byte[p][i1] - v0;
                    }
                    for d in 0..EF::D {
                        let v0 = cur_w_mrot_blind[d][i0];
                        w_mb_pt[d] = v0;
                        w_mb_dv[d] = cur_w_mrot_blind[d][i1] - v0;
                        let vm0 = cur_w_val_mrot[d][i0];
                        w_vm_pt[d] = vm0;
                        w_vm_dv[d] = cur_w_val_mrot[d][i1] - vm0;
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
                    let mut h_prot_w_v = cur_h_prot_w[i0];
                    let h_prot_w_d = cur_h_prot_w[i1] - h_prot_w_v;
                    let mut h_prot_t_v = cur_h_prot_t[i0];
                    let h_prot_t_d = cur_h_prot_t[i1] - h_prot_t_v;
                    let mut m_byte_v = cur_m_byte[i0];
                    let m_byte_d = cur_m_byte[i1] - m_byte_v;
                    let mut m_rot_v = cur_m_rot[i0];
                    let m_rot_d = cur_m_rot[i1] - m_rot_v;
                    let mut m_prot_v = cur_m_prot[i0];
                    let m_prot_d = cur_m_prot[i1] - m_prot_v;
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
                    let mut t_rot_v = cur_t_rot[i0];
                    let t_rot_d = cur_t_rot[i1] - t_rot_v;
                    let mut mask_rot_v = cur_mask_rot[i0];
                    let mask_rot_d = cur_mask_rot[i1] - mask_rot_v;
                    let mut t_prot_v = cur_t_prot[i0];
                    let t_prot_d = cur_t_prot[i1] - t_prot_v;
                    let mut mask_prot_v = cur_mask_prot[i0];
                    let mask_prot_d = cur_mask_prot[i1] - mask_prot_v;
                    let mut w_out_ct_v = cur_w_out_ct[i0];
                    let w_out_ct_d = cur_w_out_ct[i1] - w_out_ct_v;
                    let mut w_in_a_v = cur_w_in_a[i0];
                    let w_in_a_d = cur_w_in_a[i1] - w_in_a_v;
                    let mut w_priv_b_shift_v = cur_w_priv_b_shift[i0];
                    let w_priv_b_shift_d = cur_w_priv_b_shift[i1] - w_priv_b_shift_v;
                    let mut w_priv_m_v = cur_w_priv_m[i0];
                    let w_priv_m_d = cur_w_priv_m[i1] - w_priv_m_v;
                    let mut w_priv_blind_v = cur_w_priv_blind[i0];
                    let w_priv_blind_d = cur_w_priv_blind[i1] - w_priv_blind_v;

                    for t_idx in 0..5 {
                        acc[t_idx] += eval_private_lut_integrand::<F, EF>(
                            &w1_pt,
                            &wval_pt,
                            &hb_pt,
                            h_bt_v,
                            h_rot_w_v,
                            h_rot_t_v,
                            h_prot_w_v,
                            h_prot_t_v,
                            m_byte_v,
                            m_rot_v,
                            m_prot_v,
                            eq_sc_v,
                            omb_v,
                            t_byte_v,
                            mask_byte_v,
                            is_a_v,
                            is_b_v,
                            t_rot_v,
                            mask_rot_v,
                            t_prot_v,
                            mask_prot_v,
                            w_out_ct_v,
                            w_in_a_v,
                            w_priv_b_shift_v,
                            w_priv_m_v,
                            w_priv_blind_v,
                            &w_mb_pt,
                            &w_val_pt,
                            &w_vm_pt,
                            &consts,
                            m_ef,
                            rot_lo_shift,
                            rot_hi_shift,
                            c0_hi_shift,
                            priv_m_shift,
                            alpha_rot,
                            alpha_prot,
                            zeta_b,
                            zeta_r,
                            zeta_p,
                            &betas,
                            &gamma_lu,
                        );
                        if t_idx < 4 {
                            for c in 0..w1_cols {
                                w1_pt[c] += w1_dv[c];
                            }
                            for c in 0..wval_cols {
                                wval_pt[c] += wval_dv[c];
                            }
                            for p in 0..NUM_BYTE_PAIRS_LUT {
                                hb_pt[p] += hb_dv[p];
                            }
                            for d in 0..EF::D {
                                w_mb_pt[d] += w_mb_dv[d];
                                w_vm_pt[d] += w_vm_dv[d];
                            }
                            for l in 0..width {
                                w_val_pt[l] += w_val_dv[l];
                            }
                            h_bt_v += h_bt_d;
                            h_rot_w_v += h_rot_w_d;
                            h_rot_t_v += h_rot_t_d;
                            h_prot_w_v += h_prot_w_d;
                            h_prot_t_v += h_prot_t_d;
                            m_byte_v += m_byte_d;
                            m_rot_v += m_rot_d;
                            m_prot_v += m_prot_d;
                            eq_sc_v += eq_sc_d;
                            omb_v += omb_d;
                            t_byte_v += t_byte_d;
                            mask_byte_v += mask_byte_d;
                            is_a_v += is_a_d;
                            is_b_v += is_b_d;
                            t_rot_v += t_rot_d;
                            mask_rot_v += mask_rot_d;
                            t_prot_v += t_prot_d;
                            mask_prot_v += mask_prot_d;
                            w_out_ct_v += w_out_ct_d;
                            w_in_a_v += w_in_a_d;
                            w_priv_b_shift_v += w_priv_b_shift_d;
                            w_priv_m_v += w_priv_m_d;
                            w_priv_blind_v += w_priv_blind_d;
                        }
                    }
                    (
                        acc, w1_pt, w1_dv, wval_pt, wval_dv, hb_pt, hb_dv, w_mb_pt, w_mb_dv,
                        w_val_pt, w_val_dv, w_vm_pt, w_vm_dv,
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
            return Err(error("private_lut zero-wire sumcheck initial sum mismatch"));
        }
        ext_trans.append_message(b"priv-lut wire sc round", &round_evals);
        let r = ext_trans.get_challenge(b"priv-lut wire sc r");
        sumcheck_rounds.push(round_evals);
        rho_sc.push(r);

        if let Some((_, _, _, _, ref mask_coeffs, _)) = zk_mask_state {
            let cs = mask_coeffs[round];
            let r2 = r * r;
            let r3 = r2 * r;
            let r4 = r3 * r;
            mask_prefix_acc += cs[0] * r + cs[1] * r2 + cs[2] * r3 + cs[3] * r4;
        }

        let fold_in_place = |v: &mut Vec<EF>| {
            let next: Vec<EF> = (0..half)
                .map(|i| v[2 * i] + r * (v[2 * i + 1] - v[2 * i]))
                .collect();
            *v = next;
        };
        cur_w1.par_iter_mut().for_each(fold_in_place);
        cur_wval.par_iter_mut().for_each(fold_in_place);
        cur_h_byte.par_iter_mut().for_each(fold_in_place);
        cur_w_mrot_blind.par_iter_mut().for_each(fold_in_place);
        cur_w_val.par_iter_mut().for_each(fold_in_place);
        cur_w_val_mrot.par_iter_mut().for_each(fold_in_place);
        [
            &mut cur_h_bt,
            &mut cur_h_rot_w,
            &mut cur_h_rot_t,
            &mut cur_h_prot_w,
            &mut cur_h_prot_t,
            &mut cur_m_byte,
            &mut cur_m_rot,
            &mut cur_m_prot,
            &mut cur_eq_sc,
            &mut cur_one_minus_b,
            &mut cur_t_byte,
            &mut cur_mask_byte,
            &mut cur_is_a,
            &mut cur_is_b,
            &mut cur_t_rot,
            &mut cur_mask_rot,
            &mut cur_t_prot,
            &mut cur_mask_prot,
            &mut cur_w_out_ct,
            &mut cur_w_in_a,
            &mut cur_w_priv_b_shift,
            &mut cur_w_priv_m,
            &mut cur_w_priv_blind,
        ]
        .into_par_iter()
        .for_each(fold_in_place);
        cur_len = half;
    }

    let zk_mask = if let Some((mask_params, mask_st, mask_comm, _, _, mask_sum)) = zk_mask_state {
        let mask_at_rho = mask_prefix_acc;
        ext_trans.append_message(b"priv-lut wire mask_at_rho", &mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"priv-lut wire gamma_mask");
        let mw =
            mask_weights_deg4::<F, EF>(&rho_sc, gamma_mask, mask_logical_vars_deg4(dom_vars, EF::D));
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
    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT row_evals",
        &row_eval_claims,
    );
    let wire_opening = whir::lift_prove_multi_root::<F, EF, H>(
        &wire_lp,
        &mut ext_trans,
        &all_states,
        eq_rho,
        &row_eval_claims,
    )
    .map_err(convert)?;

    Ok(PrivateLutZeroWireV18Proof {
        primary_comm_root,
        lut_comm_root,
        v_primary,
        primary_opening,
        w1_comms,
        init_ntt_at_q,
        init_b0_at_q,
        delta_at_q,
        ks_target_at_q,
        bilinear_proof,
        wval_comms,
        wlu_comms,
        zk_mask,
        sumcheck_rounds,
        row_eval_claims,
        wire_opening,
        v18_proof: classical::HypercubeVirtualGkrProof::from_parts(profile_id, v18_payload),
    })
}

/// Convenience wrapper consuming `Vec<PBSTrace<F>>` into `PrivateLutZeroWireV18Proof`.
#[allow(clippy::too_many_arguments)]
pub fn prove_private_lut_v18_zero_wire_consuming<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    program: &PrivateLutZeroWireProgram<F>,
    server_comm: &ServerPrivateLutCommitment<F, EF, H>,
    gate_outputs: Vec<(Vec<F>, F)>,
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrivateLutZeroWireV18Proof<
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
    prove_private_lut_v18_zero_wire_from_streamed::<F, EF, H, R>(
        bundle,
        setup,
        program,
        server_comm,
        gate_outputs,
        builder,
        rng,
        stats,
    )
}

/// Verify a Wave-13 **Arbitrary Private-LUT Zero-Wire** proof against optional pinned
/// `(expected_primary_root, expected_lut_root)` and public `program` (0 bytes of LUT entries,
/// server primary inputs, or internal DAG wires!).
pub fn verify_private_lut_v18_zero_wire_with_hash<F, EF, H>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::VerifierSetup<H::Output>,
    program: &PrivateLutZeroWireProgram<F>,
    expected_primary_root: Option<&H::Output>,
    expected_lut_root: Option<&H::Output>,
    proof: &PrivateLutZeroWireV18Proof<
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
        return Err(error("private_lut zero-wire profile_id or hash suite mismatch"));
    }
    if let Some(exp) = expected_primary_root {
        if &proof.primary_comm_root != exp {
            return Err(error("private_lut primary_comm_root mismatch"));
        }
    }
    if let Some(exp) = expected_lut_root {
        if &proof.lut_comm_root != exp {
            return Err(error("private_lut lut_comm_root mismatch"));
        }
    }
    let cfg = &setup.inner_ref().config;
    let lwe = cfg.lwe;
    let n = cfg.n;
    let m = 2 * n;
    let l = lwe + 1;
    let k = program.gates.len();
    let k_pad = k.next_power_of_two();
    let log_n = n.ilog2() as usize;
    let g_bits = k_pad.ilog2() as usize;
    let role0 = &bundle.roles()[0];
    let role2 = &bundle.roles()[2];
    let width = role0.width();
    let zk_mode = <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::is_zk_blinding(role0);
    let acc_shape = acc::Shape::new(n, lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();

    let (b_pub, a_edges) = extract_private_lut_dag(program, lwe)?;
    let priv_vars = primary_comm_vars(program.num_private_inputs);
    let priv_half = 1usize << priv_vars;
    let lut_vars = lut_comm_vars(k, n);
    let lut_dom_vars = lut_vars + 1;
    let (w_vars, dom_vars) = priv_lut_wire_domain_vars(k, lwe, n, priv_half, zk_mode);
    let m_pad = 1usize << w_vars;
    let wire_lp = build_wire_lift_params::<F, EF>(role0, dom_vars, zk_mode)?;

    let w1_cols = COL_MROT_BLIND_BASE + EF::D;
    let wval_cols = width + EF::D;
    let wval_tables = (wval_cols + WIRE_TABLE_ROWS - 1) / WIRE_TABLE_ROWS;
    let wlu_rows_cnt = NUM_LU_EF_COLS_LUT * EF::D + 3;
    let wlu_tables = (wlu_rows_cnt + WIRE_TABLE_ROWS - 1) / WIRE_TABLE_ROWS;
    let total_tables = W1_TABLES + wval_tables + wlu_tables;

    if proof.w1_comms.len() != W1_TABLES
        || proof.wval_comms.len() != wval_tables
        || proof.wlu_comms.len() != wlu_tables
        || proof.bilinear_proof.sumcheck_rounds.len() != lut_dom_vars
        || proof.sumcheck_rounds.len() != dom_vars
        || proof.row_eval_claims.len() != total_tables
        || proof.row_eval_claims.iter().any(|v| v.len() != WIRE_TABLE_ROWS)
        || proof.init_ntt_at_q.len() != width
        || proof.init_b0_at_q.len() != width
        || proof.delta_at_q.len() != width
        || proof.ks_target_at_q.len() != width
    {
        return Err(error("private_lut zero-wire proof dimensions mismatch"));
    }

    let mut trans = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    trans.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    trans.append_message(
        b"HasteBoots Wave-13 Private-LUT Zero-Wire v18",
        &(
            profile_id,
            H::SUITE_ID,
            k as u64,
            lwe as u64,
            n as u64,
            zk_mode,
            &proof.primary_comm_root,
            &proof.lut_comm_root,
            program,
            &proof.w1_comms,
        ),
    );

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
        b"HasteBoots Wave-13 Private-LUT v18 overrides",
        &(
            &proof.init_ntt_at_q,
            &proof.init_b0_at_q,
            &proof.delta_at_q,
            &proof.ks_target_at_q,
        ),
    );

    let mut ext_seed = [0u8; 64];
    trans.get_challenge_bytes(b"HasteBoots Wave-13 Private-LUT ext seed", &mut ext_seed);
    let mut ext_trans = Transcript::<EF>::new_direct_extension::<F>();
    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT ext bind",
        &ext_seed.as_slice(),
    );

    // Verify Phase B2 bilinear private-LUT sumcheck!
    let eta_lut: Vec<EF> = (0..width + 1)
        .map(|_| ext_trans.get_challenge(b"priv-lut eta"))
        .collect();
    let (w_ntt, w_init_g, w_b0_g, target_lut) = build_private_lut_bilinear_factors::<F, EF>(
        k,
        n,
        padded_rounds,
        width,
        &mono_query,
        &q_fin_gate,
        &proof.init_ntt_at_q,
        &proof.init_b0_at_q,
        &eta_lut,
    )?;

    let mut lut_expected_sum = match (&proof.bilinear_proof.zk_mask, zk_mode) {
        (Some(zm), true) => {
            ext_trans.append_message(
                b"HasteBoots Wave-13 Private-LUT bilinear ZK mask",
                &(&zm.mask_comm, &zm.mask_sum),
            );
            target_lut + zm.mask_sum
        }
        (None, false) => target_lut,
        _ => return Err(error("private_lut bilinear ZK mask presence mismatch")),
    };

    let mut rho_lut = Vec::with_capacity(lut_dom_vars);
    for (round, revals) in proof.bilinear_proof.sumcheck_rounds.iter().enumerate() {
        if revals[0] + revals[1] != lut_expected_sum {
            return Err(error("private_lut bilinear sumcheck round consistency failed"));
        }
        ext_trans.append_message(b"priv-lut sc round", revals);
        let mut r = ext_trans.get_challenge(b"priv-lut sc r");
        if round + 1 == lut_dom_vars && r.is_zero() {
            r = EF::one();
        }
        lut_expected_sum = eval_deg3_lagrange(revals, r);
        rho_lut.push(r);
    }

    let lut_mask_at_rho = if let Some(zm) = &proof.bilinear_proof.zk_mask {
        let m_vars = mask_logical_vars_deg3(lut_dom_vars, EF::D);
        let mask_params = zk_whir_params_for::<F, EF>(role2, m_vars)?;
        ext_trans.append_message(b"priv-lut mask_at_rho", &zm.mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"priv-lut gamma_mask");
        let mw = mask_weights_deg3::<F, EF>(&rho_lut, gamma_mask, m_vars);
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

    let rho_k = &rho_lut[..log_n];
    let rho_g = &rho_lut[log_n..log_n + g_bits];
    let rho_b_lut = rho_lut[lut_vars];
    let eq_k = whir::build_eq_table(rho_k);
    let eq_g = whir::build_eq_table(rho_g);

    // Evaluate public `W_pub_ext(rho_k, rho_g, rho_b_lut)` in `O(K + N)`!
    let mut w_ntt_at_k = vec![EF::zero(); width];
    for lane in 0..width {
        let mut s = EF::zero();
        for (&w, &e) in w_ntt[lane].iter().zip(eq_k.iter()) {
            s += e * EF::from_base(w);
        }
        w_ntt_at_k[lane] = s;
    }
    let mut w_init_at_g = vec![EF::zero(); width];
    let mut w_b0_at_g = EF::zero();
    for g in 0..k {
        let eg = eq_g[g];
        w_b0_at_g += eg * w_b0_g[g];
        for lane in 0..width {
            w_init_at_g[lane] += eg * w_init_g[g][lane];
        }
    }
    let mut w_pub_lo = w_b0_at_g;
    for lane in 0..width {
        w_pub_lo += w_init_at_g[lane] * w_ntt_at_k[lane];
    }
    let w_pub_at_rho = (EF::one() - rho_b_lut) * w_pub_lo;

    let bilinear_term =
        w_pub_at_rho * proof.bilinear_proof.m_rot_at_rho * proof.bilinear_proof.l_hat_at_rho
            + lut_mask_at_rho;
    if bilinear_term != lut_expected_sum {
        return Err(error("private_lut bilinear sumcheck terminal check failed"));
    }

    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT bilinear evals",
        &(
            &proof.bilinear_proof.l_hat_at_rho,
            &proof.bilinear_proof.m_rot_at_rho,
        ),
    );
    let lut_params_zk = zk_whir_params_for::<F, EF>(role2, lut_vars + 1)?;
    let lut_comm = WhirCommitment {
        root: proof.lut_comm_root.clone(),
    };
    whir::verify_zk::<F, EF, H, _>(
        &lut_params_zk,
        &mut ext_trans,
        &lut_comm,
        lut_vars + 1,
        proof.bilinear_proof.l_hat_at_rho,
        &proof.bilinear_proof.lut_opening,
        |pt| {
            let mut eq = EF::one();
            for (&a, &b) in rho_lut.iter().zip(pt.iter()) {
                eq *= (EF::one() - a) * (EF::one() - b) + a * b;
            }
            Ok(eq)
        },
    )
    .map_err(convert)?;

    // Verify Phase C!
    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT W_val comms",
        &proof.wval_comms,
    );
    let alpha_rot = ext_trans.get_challenge(b"priv-lut alpha_rot");
    let alpha_prot = ext_trans.get_challenge(b"priv-lut alpha_prot");
    let zeta_b = ext_trans.get_challenge(b"priv-lut zeta_b");
    let zeta_r = ext_trans.get_challenge(b"priv-lut zeta_r");
    let zeta_p = ext_trans.get_challenge(b"priv-lut zeta_p");

    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT W_lu comms",
        &proof.wlu_comms,
    );

    let rho_prim: Vec<EF> = (0..priv_vars)
        .map(|_| ext_trans.get_challenge(b"priv-lut rho_prim"))
        .collect();
    let mut rho_b_prim = ext_trans.get_challenge(b"priv-lut rho_b_prim");
    if rho_b_prim.is_zero() {
        rho_b_prim = EF::one();
    }
    let mut rho_prim_full = rho_prim.clone();
    rho_prim_full.push(rho_b_prim);
    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT v_primary",
        &proof.v_primary,
    );
    let primary_params_zk = zk_whir_params_for::<F, EF>(role2, priv_vars + 1)?;
    let primary_comm = WhirCommitment {
        root: proof.primary_comm_root.clone(),
    };
    whir::verify_zk::<F, EF, H, _>(
        &primary_params_zk,
        &mut ext_trans,
        &primary_comm,
        priv_vars + 1,
        proof.v_primary,
        &proof.primary_opening,
        |pt| {
            let mut eq = EF::one();
            for (&a, &b) in rho_prim_full.iter().zip(pt.iter()) {
                eq *= (EF::one() - a) * (EF::one() - b) + a * b;
            }
            Ok(eq)
        },
    )
    .map_err(convert)?;

    let r_sc: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-lut r_sc"))
        .collect();
    let r_wire: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-lut r_wire"))
        .collect();
    let r_out = ext_trans.get_challenge(b"priv-lut r_out");
    let r_shift = ext_trans.get_challenge(b"priv-lut r_shift");
    let betas: Vec<EF> = (0..(6 + NUM_BYTE_PAIRS_LUT + 5))
        .map(|_| ext_trans.get_challenge(b"priv-lut beta"))
        .collect();
    let gamma_lin: Vec<EF> = (0..11)
        .map(|_| ext_trans.get_challenge(b"priv-lut gamma_lin"))
        .collect();
    let gamma_delta: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-lut gamma_delta"))
        .collect();
    let gamma_ks: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-lut gamma_ks"))
        .collect();
    let gamma_lu = [gamma_lin[5], gamma_lin[6], gamma_lin[7]];

    let (
        w_out_ct_lo,
        w_in_a_lo,
        w_priv_b_shift_lo,
        w_priv_m_lo,
        w_priv_blind_lo,
        w_mrot_blind_lo,
        w_val_lo,
        w_val_mrot_lo,
        target_comb,
    ) = build_private_lut_wire_linear_weights::<F, EF>(
        program,
        &b_pub,
        &a_edges,
        &proof.v18_proof.inner_ref().final_acc_b0s,
        n,
        lwe,
        padded_rounds,
        width,
        m_pad,
        priv_half,
        &mono_query,
        &ks_ext_query,
        &proof.delta_at_q,
        &proof.ks_target_at_q,
        &r_wire,
        r_out,
        r_shift,
        &rho_prim,
        rho_b_prim,
        proof.v_primary,
        rho_g,
        rho_b_lut,
        proof.bilinear_proof.m_rot_at_rho,
        &gamma_lin,
        &gamma_delta,
        &gamma_ks,
    )?;

    let mut expected_sum = match (&proof.zk_mask, zk_mode) {
        (Some(zm), true) => {
            ext_trans.append_message(
                b"HasteBoots Wave-13 Private-LUT ZK mask",
                &(&zm.mask_comm, &zm.mask_sum),
            );
            target_comb + zm.mask_sum
        }
        (None, false) => target_comb,
        _ => return Err(error("private_lut wire ZK mask presence mismatch")),
    };

    let mut rho_sc = Vec::with_capacity(dom_vars);
    for round_evals in &proof.sumcheck_rounds {
        if round_evals[0] + round_evals[1] != expected_sum {
            return Err(error("private_lut zero-wire sumcheck round consistency failed"));
        }
        ext_trans.append_message(b"priv-lut wire sc round", round_evals);
        let r = ext_trans.get_challenge(b"priv-lut wire sc r");
        expected_sum = eval_deg4_lagrange(round_evals, r);
        rho_sc.push(r);
    }

    let mask_at_rho = if let Some(zm) = &proof.zk_mask {
        let m_vars = mask_logical_vars_deg4(dom_vars, EF::D);
        let mask_params = mask_zk_params::<F, EF>(role2, m_vars)?;
        ext_trans.append_message(b"priv-lut wire mask_at_rho", &zm.mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"priv-lut wire gamma_mask");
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

    let flat_row = |table_start: usize, col: usize| -> EF {
        proof.row_eval_claims[table_start + col / WIRE_TABLE_ROWS][col % WIRE_TABLE_ROWS]
    };
    let mut w1_eval = vec![EF::zero(); w1_cols];
    for c in 0..w1_cols {
        w1_eval[c] = flat_row(0, c);
    }
    let mut wval_eval = vec![EF::zero(); wval_cols];
    for c in 0..wval_cols {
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
    let mut h_byte_eval = [EF::zero(); NUM_BYTE_PAIRS_LUT];
    for p in 0..NUM_BYTE_PAIRS_LUT {
        h_byte_eval[p] = reconstruct_ef(p);
    }
    let h_bt_eval = reconstruct_ef(NUM_BYTE_PAIRS_LUT);
    let h_rot_w_eval = reconstruct_ef(NUM_BYTE_PAIRS_LUT + 1);
    let h_rot_t_eval = reconstruct_ef(NUM_BYTE_PAIRS_LUT + 2);
    let h_prot_w_eval = reconstruct_ef(NUM_BYTE_PAIRS_LUT + 3);
    let h_prot_t_eval = reconstruct_ef(NUM_BYTE_PAIRS_LUT + 4);
    let m_base = NUM_LU_EF_COLS_LUT * EF::D;
    let m_byte_eval = flat_row(wlu_start, m_base);
    let m_rot_eval = flat_row(wlu_start, m_base + 1);
    let m_prot_eval = flat_row(wlu_start, m_base + 2);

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
    for g in 0..k {
        let base = g * l;
        for r in 0..lwe {
            is_a_v += one_minus_b * eq_rho_lo[base + r];
        }
        is_b_v += one_minus_b * eq_rho_lo[base + lwe];
    }

    let c_vars = (n / width).ilog2() as usize;
    let q_poly = &mono_query[..c_vars];
    let delta_rows_table = mono::eval_all_delta_rows::<F>(n, width, q_poly).map_err(convert)?;
    let priv_rot_table = eval_all_priv_rot_table::<F, EF>(n, &eq_k)?;

    let mut t_rot_v = EF::zero();
    let mut mask_rot_v = EF::zero();
    let mut t_prot_v = EF::zero();
    let mut mask_prot_v = EF::zero();
    for t in 0..m {
        let wt = one_minus_b * eq_rho_lo[t];
        let mut vr = EF::from_base(u64_to_f::<F>(t as u64));
        let mut ap = alpha_rot;
        for lane in 0..width {
            vr += ap * EF::from_base(delta_rows_table[t][lane]);
            ap *= alpha_rot;
        }
        t_rot_v += wt * vr;
        mask_rot_v += wt;

        let mut vp = EF::from_base(u64_to_f::<F>(t as u64));
        let mut a_p = alpha_prot;
        for d in 0..EF::D {
            vp += a_p * EF::from_base(priv_rot_table[t].as_base_slice()[d]);
            a_p *= alpha_prot;
        }
        t_prot_v += wt * vp;
        mask_prot_v += wt;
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
    let w_priv_b_shift_v = dot_lo(&w_priv_b_shift_lo);
    let w_priv_m_v = dot_lo(&w_priv_m_lo);
    let w_priv_blind_v = dot_lo(&w_priv_blind_lo);
    let w_mrot_blind_v: Vec<EF> = w_mrot_blind_lo.iter().map(|v| dot_lo(v)).collect();
    let w_val_v: Vec<EF> = w_val_lo.iter().map(|v| dot_lo(v)).collect();
    let w_val_mrot_v: Vec<EF> = w_val_mrot_lo.iter().map(|v| dot_lo(v)).collect();

    let rot_lo_bound = m.min(256);
    let rot_hi_bound = m.div_ceil(256);
    let c0_hi_bound = (m + 2).div_ceil(256);
    let priv_m_shift_u = if program.num_private_inputs > 0 {
        256 - program.plaintext_modulus
    } else {
        0
    };
    let rot_lo_shift = EF::from_base(u64_to_f::<F>((256 - rot_lo_bound) as u64));
    let rot_hi_shift = EF::from_base(u64_to_f::<F>((256 - rot_hi_bound) as u64));
    let c0_hi_shift = EF::from_base(u64_to_f::<F>((256 - c0_hi_bound) as u64));
    let priv_m_shift = EF::from_base(u64_to_f::<F>(priv_m_shift_u as u64));
    let consts = ZeroWireConsts::<EF>::new::<F>();
    let m_ef = EF::from_base(u64_to_f::<F>(m as u64));

    let terminal = eval_private_lut_integrand::<F, EF>(
        &w1_eval,
        &wval_eval,
        &h_byte_eval,
        h_bt_eval,
        h_rot_w_eval,
        h_rot_t_eval,
        h_prot_w_eval,
        h_prot_t_eval,
        m_byte_eval,
        m_rot_eval,
        m_prot_eval,
        eq_sc_val,
        one_minus_b,
        t_byte_v,
        mask_byte_v,
        is_a_v,
        is_b_v,
        t_rot_v,
        mask_rot_v,
        t_prot_v,
        mask_prot_v,
        w_out_ct_v,
        w_in_a_v,
        w_priv_b_shift_v,
        w_priv_m_v,
        w_priv_blind_v,
        &w_mrot_blind_v,
        &w_val_v,
        &w_val_mrot_v,
        &consts,
        m_ef,
        rot_lo_shift,
        rot_hi_shift,
        c0_hi_shift,
        priv_m_shift,
        alpha_rot,
        alpha_prot,
        zeta_b,
        zeta_r,
        zeta_p,
        &betas,
        &gamma_lu,
    ) + mask_at_rho;

    if terminal != expected_sum {
        return Err(error("private_lut zero-wire sumcheck terminal verification failed"));
    }

    let all_comms: Vec<WhirCommitment<H::Output>> = proof
        .w1_comms
        .iter()
        .chain(proof.wval_comms.iter())
        .chain(proof.wlu_comms.iter())
        .cloned()
        .collect();
    ext_trans.append_message(
        b"HasteBoots Wave-13 Private-LUT row_evals",
        &proof.row_eval_claims,
    );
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
