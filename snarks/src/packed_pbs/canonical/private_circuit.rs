//! Wave-12 Composed True Zero-Wire DAG ZKP with **Server-Private Primary Inputs** and
//! **Server-Private Bootstrapping Gate Kinds (LUTs)** (`PrivateCircuitZeroWireV18Proof`):
//!
//! Combines `ZeroWireWiredV18Proof` (`0` internal gate-output bytes, full DAG wire hiding) with:
//! 1. **Server-Private Primary Inputs** `m_i ∈ {0, ..., p - 1}` (`2 <= p <= 256`), injected as
//!    noiseless LWE plaintexts `(a = 0, b = Δ · m_i)` into arbitrary linear combinations with
//!    public client ciphertexts and hidden internal DAG wires!
//! 2. **Server-Private Gate Kinds (LUT Selection)** `lut_id_g ∈ {0, ..., U - 1}` for any
//!    `GateLutSpec::Private` bootstrapping gate in the DAG (while `GateLutSpec::Public(u)` gates
//!    remain bound to public LUT index `u`), enforced directly by `T_init` Haböck LogUp with
//!    ZERO extra Booleanity sumchecks and ZERO extra `v18` rounds!
//!
//! Security & Zero-Knowledge guarantees (strictly `pow_bits = 0`, zero MCA, BEEP `m = 5`):
//! - Server pre-commits `(m_0..m_{N_priv-1}, lut_id_0..lut_id_{K-1})` ONCE offline in a `b = 1`-
//!   blinded Shamir-safe ZK-WHIR commitment `ServerPrivateCircuitCommitment` (`< 1 ms` offline).
//! - All 4 extra private-circuit columns (`COL_LUT_ID`, `COL_PRIV_B_SHIFT`, `COL_PRIV_M`,
//!   `COL_PRIV_BLIND`) fit in the spare slots `24..28 <= 32` of `W_1` (`W1_TABLES = 2`, ZERO extra
//!   Merkle roots!).
//! - Range membership `m_i ∈ [0, p)` is enforced by adding 1 byte-range pair (`m_i ∈ [0, 256)`
//!   and `m_i + (256 - p) ∈ [0, 256)`) to the existing `[0..256)` LogUp table.
//! - Offline commitment binding opens `server_comm_root` at `(rho_priv, rho_b)` (`rho_b != 0`),
//!   yielding a uniform blinded scalar `v_srv = (1 - rho_b) S_lo(rho_priv) + rho_b R_srv(rho_priv)`
//!   that matches `W_1`'s `(COL_PRIV_M, COL_LUT_ID, COL_PRIV_BLIND)` inside the single degree-4
//!   Zero-Wire sumcheck (with optional CFS17 degree-4 ZK mask under `--zk`).
use super::zero_wire::{
    COL_A_BASE, COL_C0_HI, COL_C0_LO, COL_INV_A, COL_INV_R, COL_IS_WRAP, COL_OUT_CT, COL_R_BASE,
    COL_ROT_HI, COL_ROT_LO, GOLDILOCKS_MODULUS, W1_TABLES, WIRE_TABLE_ROWS, ZeroWireConsts,
    ZeroWireZkMaskProof, backward_matrix_pair_weights, batch_invert_ef, build_init_lookup_tables,
    build_wire_lift_params, check_goldilocks, eval_deg4_lagrange, f_to_u64, mask_logical_vars_deg4,
    mask_weights_deg4, mask_zk_params, mat_transpose_mul_ext, pack_rows_for_lift, u64_to_f,
};
use super::*;
use algebra::{AbstractExtensionField, Field, NTTField, matrix_weighted::MatrixPair};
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

const W1_PRIV_COLS: usize = 28; // fits inside W1_TABLES = 2 (32 slots)!
const COL_LUT_ID: usize = 24;
const COL_PRIV_B_SHIFT: usize = 25;
const COL_PRIV_M: usize = 26;
const COL_PRIV_BLIND: usize = 27;

const NUM_BYTE_PAIRS_PRIV: usize = 13; // 23 mod-switch + 2 priv_m range + 1 zero-pad = 26
const NUM_LU_EF_COLS_PRIV: usize = NUM_BYTE_PAIRS_PRIV + 5; // 13 h_byte + h_bt + h_rot_w/t + h_init_w/t

/// Per-gate LUT specification: either a public catalog index or a server-private gate kind!
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum GateLutSpec {
    /// Gate uses fixed public LUT `lut_catalog[idx]`.
    Public(usize),
    /// Server privately chooses gate kind `lut_id ∈ 0..lut_catalog.len()` (hidden in ZKP!).
    Private,
}

/// Public description of a single PBS gate in a `PrivateCircuitZeroWireProgram`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateCircuitGate<F> {
    /// Linear combination of public `client_inputs` `(client_input_idx, coeff)`.
    pub pub_input_terms: Vec<(usize, F)>,
    /// Linear combination of **server-private primary inputs** `(priv_input_idx, coeff)`,
    /// each contributing `coeff * delta * m_i` to the gate's LWE body `input_b`.
    pub priv_input_terms: Vec<(usize, F)>,
    /// Linear combination of previous gate outputs `(prev_gate_idx < gate_idx, coeff)` (hidden wires!).
    pub wire_terms: Vec<(usize, F)>,
    /// Public additive constant offset on `input_b`.
    pub bias_b: F,
    /// Public or server-private bootstrapping gate kind (LUT selection from `lut_catalog`).
    pub lut_spec: GateLutSpec,
}

/// Public circuit description for Wave-12 Zero-Wire DAG with server-private primary inputs & gate kinds.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateCircuitZeroWireProgram<F> {
    /// Public client primary input ciphertexts `(a, b)`.
    pub client_inputs: Vec<(Vec<F>, F)>,
    /// Number of server-private primary plaintext inputs `m_0..m_{N_priv-1} ∈ {0..p-1}`.
    pub num_private_inputs: usize,
    /// Plaintext modulus `p ∈ 2..=256` (ignored if `num_private_inputs == 0`).
    pub plaintext_modulus: usize,
    /// Plaintext scaling factor `Δ` for noiseless server primary inputs `b_i = Δ · m_i`.
    pub delta: F,
    /// Public catalog of candidate gate LUTs (`0..U`, each of length `N`).
    pub lut_catalog: Vec<Vec<F>>,
    /// Topological sequence of `K` PBS gates.
    pub gates: Vec<PrivateCircuitGate<F>>,
    /// Gate indices whose output ciphertexts are public circuit outputs.
    pub output_gates: Vec<usize>,
    /// Public output ciphertexts matching `output_gates`.
    pub outputs: Vec<(Vec<F>, F)>,
}

/// Server's private witness: secret primary plaintext inputs and per-gate LUT indices.
#[derive(Clone, Debug)]
pub struct ServerPrivateCircuitWitness {
    /// Secret primary inputs `m_i ∈ 0..plaintext_modulus` (`len == num_private_inputs`).
    pub private_primary_inputs: Vec<u8>,
    /// Gate LUT indices `0..lut_catalog.len()` (`len == gates.len()`).
    pub gate_lut_ids: Vec<usize>,
}

/// Reusable offline hiding ZK-WHIR commitment to server's private primary inputs & gate kinds.
pub struct ServerPrivateCircuitCommitment<F, EF, H>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    num_private_inputs: usize,
    plaintext_modulus: usize,
    num_gates: usize,
    lut_catalog_len: usize,
    priv_vars: usize,
    params_zk: WhirParams<F, EF>,
    comm: WhirCommitment<H::Output>,
    state: ZkState<F, H>,
    s_hat: Vec<F>,
    witness: ServerPrivateCircuitWitness,
}

impl<F, EF, H> ServerPrivateCircuitCommitment<F, EF, H>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    pub fn root(&self) -> H::Output {
        self.comm.root
    }

    pub fn num_private_inputs(&self) -> usize {
        self.num_private_inputs
    }

    pub fn num_gates(&self) -> usize {
        self.num_gates
    }
}

/// Complete Wave-12 **Zero-Wire Private-Circuit** proof (`0` internal wire bytes, hidden server
/// primary inputs, and hidden bootstrapping gate kinds!).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivateCircuitZeroWireV18Proof<F: Field, EF: Field, S, B, M, O = Digest512> {
    /// Public hiding commitment root to the server's private primary inputs & gate kinds.
    pub server_comm_root: O,
    /// Uniform blinded evaluation `S_priv(rho_priv, rho_b)` (`rho_b != 0` mixes uniform `R_srv`!).
    pub v_srv: EF,
    /// Shamir-safe ZK-WHIR opening of `server_comm_root` at `(rho_priv, rho_b)`.
    pub srv_opening: ZkProof<F, EF, O>,
    /// Wire + Goldilocks mod-switch + private columns (`W_1`, `W1_TABLES = 2` LiftWHIR roots).
    pub w1_comms: Vec<WhirCommitment<O>>,
    /// Claimed `v18` terminal evaluations bound by the zero-wire proof (`4 * width` field elements).
    pub init_ntt_at_q: Vec<F>,
    pub init_b0_at_q: Vec<F>,
    pub delta_at_q: Vec<F>,
    pub ks_target_at_q: Vec<F>,
    /// Lookup-value table commitments (`W_val`).
    pub wval_comms: Vec<WhirCommitment<O>>,
    /// LogUp inverse + multiplicity table commitments (`W_lu`).
    pub wlu_comms: Vec<WhirCommitment<O>>,
    /// Optional CFS17 degree-4 ZK mask proof (present iff `zk_mode == true`).
    pub zk_mask: Option<ZeroWireZkMaskProof<F, EF, O>>,
    /// `dom_vars` degree-4 sumcheck round polynomials `[g(0), g(1), g(2), g(3), g(4)]`.
    pub sumcheck_rounds: Vec<[EF; 5]>,
    /// Opened evaluations of every physical row of `W_1`, `W_val`, and `W_lu` at `rho_sc`.
    pub row_eval_claims: Vec<Vec<EF>>,
    /// ONE batched LiftWHIR multi-root opening across `W_1`, `W_val`, and `W_lu` at `eq(rho_sc)`.
    pub wire_opening: LiftMultiRootProof<F, EF, O>,
    /// Inner `Protocol-18` Hypercube-Stacked PBS proof (run in zero-wire mode).
    pub v18_proof: classical::HypercubeVirtualGkrProof<F, EF, S, B, M, O>,
}

fn priv_comm_vars(num_private_inputs: usize, num_gates: usize) -> usize {
    let entries = (num_private_inputs + num_gates).max(2);
    entries.next_power_of_two().ilog2().max(2) as usize
}

fn priv_comm_zk_params<F, EF>(
    role2: &MwWhirParams<F, EF>,
    priv_vars: usize,
) -> Result<WhirParams<F, EF>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
{
    let w = role2.whir();
    WhirParams::<F, EF>::new_zk(priv_vars + 1, w.blowup, w.queries[0], w.pow_bits)
        .and_then(|p| p.with_beep_samples(w.beep_samples))
        .map_err(convert)
}

fn priv_wire_domain_vars(
    k: usize,
    lwe: usize,
    n: usize,
    num_luts: usize,
    priv_half: usize,
    zk_mode: bool,
) -> (usize, usize) {
    let l = lwe + 1;
    let m = 2 * n;
    let min_entries = (k * l)
        .max(256)
        .max(m)
        .max(num_luts * m)
        .max(priv_half)
        .max(1024);
    let m_pad = min_entries.next_power_of_two();
    let w_vars = m_pad.ilog2() as usize;
    let dom_vars = w_vars + usize::from(zk_mode);
    (w_vars, dom_vars)
}

/// Offline server preprocessing: commit server's private primary plaintext inputs and gate kinds
/// ONCE in a `b = 1`-blinded Shamir-safe ZK-WHIR commitment (`< 1 ms` offline!).
#[allow(clippy::too_many_arguments)]
pub fn preprocess_server_private_circuit_inputs<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    num_private_inputs: usize,
    plaintext_modulus: usize,
    num_gates: usize,
    lut_catalog_len: usize,
    witness: ServerPrivateCircuitWitness,
    rng: &mut R,
) -> Result<ServerPrivateCircuitCommitment<F, EF, H>, Error>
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
    if num_gates == 0 || lut_catalog_len == 0 {
        return Err(error("private circuit requires non-empty gates and lut_catalog"));
    }
    if num_private_inputs > 0 && !(2..=256).contains(&plaintext_modulus) {
        return Err(error("private circuit plaintext_modulus must be in 2..=256"));
    }
    if witness.private_primary_inputs.len() != num_private_inputs
        || witness.gate_lut_ids.len() != num_gates
    {
        return Err(error("server private circuit witness length mismatch"));
    }
    if num_private_inputs > 0
        && witness
            .private_primary_inputs
            .iter()
            .any(|&m| (m as usize) >= plaintext_modulus)
    {
        return Err(error("server private primary input >= plaintext_modulus"));
    }
    if witness.gate_lut_ids.iter().any(|&u| u >= lut_catalog_len) {
        return Err(error("server private gate lut_id >= lut_catalog_len"));
    }

    let priv_vars = priv_comm_vars(num_private_inputs, num_gates);
    let priv_half = 1usize << priv_vars;
    let mut s_hat = vec![F::zero(); 2 * priv_half];
    for (i, &m) in witness.private_primary_inputs.iter().enumerate() {
        s_hat[i] = u64_to_f::<F>(m as u64);
    }
    for (g, &u) in witness.gate_lut_ids.iter().enumerate() {
        s_hat[num_private_inputs + g] = u64_to_f::<F>(u as u64);
    }
    // `b = 1` blinding half: uniform random `R_srv` (guarantees 100% uniform `v_srv`!).
    for slot in &mut s_hat[priv_half..2 * priv_half] {
        *slot = F::random(rng);
    }

    let role2 = &bundle.roles()[2];
    let params_zk = priv_comm_zk_params::<F, EF>(role2, priv_vars)?;
    let (comm, state) =
        whir::commit_zk::<F, EF, H, R>(&params_zk, &s_hat, rng).map_err(convert)?;

    Ok(ServerPrivateCircuitCommitment {
        num_private_inputs,
        plaintext_modulus,
        num_gates,
        lut_catalog_len,
        priv_vars,
        params_zk,
        comm,
        state,
        s_hat,
        witness,
    })
}

fn extract_private_circuit_dag<F: Field>(
    program: &PrivateCircuitZeroWireProgram<F>,
    lwe: usize,
    n: usize,
) -> Result<(Vec<F>, Vec<Vec<(usize, F)>>), Error> {
    let k = program.gates.len();
    let l = lwe + 1;
    let u_cnt = program.lut_catalog.len();
    if k == 0
        || u_cnt == 0
        || program.output_gates.len() != program.outputs.len()
        || program.client_inputs.iter().any(|(a, _)| a.len() != lwe)
        || program.outputs.iter().any(|(a, _)| a.len() != lwe)
        || program.lut_catalog.iter().any(|lut| lut.len() != n)
    {
        return Err(error("private circuit zero-wire program dimension mismatch"));
    }
    if program.num_private_inputs > 0 && !(2..=256).contains(&program.plaintext_modulus) {
        return Err(error("private circuit plaintext_modulus must be in 2..=256"));
    }
    let mut b_pub = vec![F::zero(); k * l];
    let mut a_edges: Vec<Vec<(usize, F)>> = vec![Vec::new(); k];
    for (g, gate) in program.gates.iter().enumerate() {
        if let GateLutSpec::Public(u) = gate.lut_spec {
            if u >= u_cnt {
                return Err(error("private circuit public lut index out of bounds"));
            }
        }
        let base = g * l;
        b_pub[base + lwe] += gate.bias_b;
        for &(i, coeff) in &gate.pub_input_terms {
            let inp = program
                .client_inputs
                .get(i)
                .ok_or_else(|| error("private circuit client_input index out of bounds"))?;
            for j in 0..lwe {
                b_pub[base + j] += coeff * inp.0[j];
            }
            b_pub[base + lwe] += coeff * inp.1;
        }
        for &(pi, _) in &gate.priv_input_terms {
            if pi >= program.num_private_inputs {
                return Err(error("private circuit priv_input index out of bounds"));
            }
        }
        for &(prev, coeff) in &gate.wire_terms {
            if prev >= g {
                return Err(error("private circuit wire DAG cycle or forward reference"));
            }
            a_edges[g].push((prev, coeff));
        }
    }
    Ok((b_pub, a_edges))
}

#[allow(clippy::too_many_arguments)]
fn build_private_circuit_linear_weights<F, EF>(
    program: &PrivateCircuitZeroWireProgram<F>,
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
    q_fin_gate: &[MatrixPair<F>],
    ks_ext_query: &[MatrixPair<F>],
    init_ntt_at_q: &[F],
    init_b0_at_q: &[F],
    delta_at_q: &[F],
    ks_target_at_q: &[F],
    r_wire: &[EF],
    r_out: EF,
    r_shift: EF,
    r_pub_lut: EF,
    rho_priv: &[EF],
    rho_b: EF,
    v_srv: EF,
    gamma_lin: &[EF], // length 12
    gamma_delta: &[EF],
    gamma_init_ntt: &[EF],
    gamma_init_b0: &[EF],
    gamma_ks: &[EF],
) -> Result<
    (
        Vec<EF>,      // w_out_ct
        Vec<EF>,      // w_in_a
        Vec<EF>,      // w_lut_id
        Vec<EF>,      // w_priv_b_shift
        Vec<EF>,      // w_priv_m
        Vec<EF>,      // w_priv_blind
        Vec<Vec<EF>>, // w_val[0..width]
        Vec<EF>,      // w_val_b0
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
    let g_init_ntt = gamma_lin[4];
    let g_init_b0 = gamma_lin[5];
    // gamma_lin[6..9] are LogUp global sums (handled in integrand)
    let g_priv_shift = gamma_lin[9];
    let g_pub_lut = gamma_lin[10];
    let g_srv_bind = gamma_lin[11];

    let mut w_out_ct = vec![EF::zero(); m_pad];
    let mut w_in_a = vec![EF::zero(); m_pad];
    let mut w_lut_id = vec![EF::zero(); m_pad];
    let mut w_priv_b_shift = vec![EF::zero(); m_pad];
    let mut w_priv_m = vec![EF::zero(); m_pad];
    let mut w_priv_blind = vec![EF::zero(); m_pad];
    let mut w_val: Vec<Vec<EF>> = (0..width).map(|_| vec![EF::zero(); m_pad]).collect();
    let mut w_val_b0 = vec![EF::zero(); m_pad];
    let mut target_comb = EF::zero();

    // 1. DAG wire routing: `in_ct - A_wire * out_ct - priv_b_shift == b_pub`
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
        // Subtract private primary-input shift on the LWE body slot `j == lwe`!
        w_priv_b_shift[base + lwe] -= g_wire * eq_wire[base + lwe];
    }

    // 2. Public output binding: `out_ct[og, 0..L] == program.outputs[pos]`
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

    // 7. Private primary-input linear shift consistency:
    //    `COL_PRIV_B_SHIFT[g*L + lwe] == sum_{(i, c)} c * delta * COL_PRIV_M[i]` (target == 0!)
    let mut rs_pow = g_priv_shift;
    for g in 0..k {
        w_priv_b_shift[g * l + lwe] += rs_pow;
        for &(pi, coeff) in &program.gates[g].priv_input_terms {
            w_priv_m[pi] -= rs_pow * EF::from_base(coeff * program.delta);
        }
        rs_pow *= r_shift;
    }

    // 8. Public gate LUT binding for `GateLutSpec::Public(u)` gates:
    let mut rl_pow = g_pub_lut;
    for (g, gate) in program.gates.iter().enumerate() {
        if let GateLutSpec::Public(u) = gate.lut_spec {
            w_lut_id[g * l + lwe] += rl_pow;
            target_comb += rl_pow * EF::from_base(u64_to_f::<F>(u as u64));
            rl_pow *= r_pub_lut;
        }
    }

    // 9. Offline `server_comm_root` binding:
    //    `(1 - rho_b) * S_lo(rho_priv) + rho_b * R_srv(rho_priv) == v_srv`
    let eq_p = whir::build_eq_table(rho_priv);
    let om_rhob = EF::one() - rho_b;
    let s_lo_scale = g_srv_bind * om_rhob;
    let s_hi_scale = g_srv_bind * rho_b;
    for i in 0..program.num_private_inputs {
        w_priv_m[i] += s_lo_scale * eq_p[i];
    }
    for g in 0..k {
        w_lut_id[g * l + lwe] += s_lo_scale * eq_p[program.num_private_inputs + g];
    }
    for j in 0..priv_half {
        w_priv_blind[j] += s_hi_scale * eq_p[j];
    }
    target_comb += g_srv_bind * v_srv;

    Ok((
        w_out_ct,
        w_in_a,
        w_lut_id,
        w_priv_b_shift,
        w_priv_m,
        w_priv_blind,
        w_val,
        w_val_b0,
        target_comb,
    ))
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn eval_private_circuit_integrand<F: Field, EF: AbstractExtensionField<F>>(
    w1: &[EF],
    wval: &[EF],
    h_byte: &[EF],
    h_bt: EF,
    h_rot_w: EF,
    h_rot_t: EF,
    h_init_w: EF,
    h_init_t: EF,
    m_byte: EF,
    m_rot: EF,
    m_init: EF,
    eq_sc_val: EF,
    one_minus_b: EF,
    t_byte_v: EF,
    mask_byte_v: EF,
    is_a_v: EF,
    is_b_v: EF,
    t_rot_v: EF,
    mask_rot_v: EF,
    t_init_v: EF,
    mask_init_v: EF,
    w_out_ct_v: EF,
    w_in_a_v: EF,
    w_lut_id_v: EF,
    w_priv_b_shift_v: EF,
    w_priv_m_v: EF,
    w_priv_blind_v: EF,
    w_val_v: &[EF],
    w_val_b0_v: EF,
    consts: &ZeroWireConsts<EF>,
    m_ef: EF,
    rot_lo_shift: EF,
    rot_hi_shift: EF,
    c0_hi_shift: EF,
    priv_m_shift: EF,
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

    // 26 byte-range expressions paired into 13 checks (23 mod-switch + 2 priv_m + 1 zero-pad):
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
    for p in 0..NUM_BYTE_PAIRS_PRIV {
        let d0 = zeta_b - byte_exprs[2 * p];
        let d1 = zeta_b - byte_exprs[2 * p + 1];
        acc_zero += betas[6 + p] * (h_byte[p] * d0 * d1 - (d0 + d1));
    }
    let b_off = 6 + NUM_BYTE_PAIRS_PRIV;
    acc_zero += betas[b_off] * (h_bt * (zeta_b - t_byte_v) - mask_byte_v * m_byte);

    let mut f_rot = rot;
    let mut ap = alpha_rot;
    for l in 0..width {
        f_rot += ap * wval[l];
        ap *= alpha_rot;
    }
    acc_zero += betas[b_off + 1] * (h_rot_w * (zeta_r - f_rot) - is_a_v);
    acc_zero += betas[b_off + 2] * (h_rot_t * (zeta_r - t_rot_v) - mask_rot_v * m_rot);

    // `f_init` uses the PRIVATE committed column `w1[COL_LUT_ID]` directly!
    let mut f_init =
        w1[COL_LUT_ID] + alpha_init * rot + (alpha_init * alpha_init) * wval[width];
    let mut ai = alpha_init * alpha_init * alpha_init;
    for l in 0..width {
        f_init += ai * wval[l];
        ai *= alpha_init;
    }
    acc_zero += betas[b_off + 3] * (h_init_w * (zeta_i - f_init) - is_b_v);
    acc_zero += betas[b_off + 4] * (h_init_t * (zeta_i - t_init_v) - mask_init_v * m_init);

    // Combined linear inner product across `W_1` and `W_val`:
    let mut lin = w_out_ct_v * w1[COL_OUT_CT]
        + w_in_a_v * (a_lo + c2_32 * a_hi)
        + w_lut_id_v * w1[COL_LUT_ID]
        + w_priv_b_shift_v * w1[COL_PRIV_B_SHIFT]
        + w_priv_m_v * w1[COL_PRIV_M]
        + w_priv_blind_v * w1[COL_PRIV_BLIND]
        + w_val_b0_v * wval[width];
    for l in 0..width {
        lin += w_val_v[l] * wval[l];
    }

    let mut h_byte_sum = EF::zero();
    for p in 0..NUM_BYTE_PAIRS_PRIV {
        h_byte_sum += h_byte[p];
    }
    let lu_sums = gamma_lu[0] * (h_byte_sum - h_bt)
        + gamma_lu[1] * (h_rot_w - h_rot_t)
        + gamma_lu[2] * (h_init_w - h_init_t);

    eq_sc_val * acc_zero + lin + one_minus_b * lu_sums
}

/// Prove a Zero-Wire DAG with server-private primary inputs & private bootstrapping gate kinds!
#[allow(clippy::too_many_arguments)]
pub fn prove_private_circuit_v18_zero_wire_from_streamed<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    program: &PrivateCircuitZeroWireProgram<F>,
    server_comm: &ServerPrivateCircuitCommitment<F, EF, H>,
    gate_outputs: Vec<(Vec<F>, F)>,
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrivateCircuitZeroWireV18Proof<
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
        return Err(error("private circuit zero-wire profile or hash suite mismatch"));
    }
    let cfg = &setup.inner_ref().verifier().config;
    let lwe = cfg.lwe;
    let n = cfg.n;
    let m = 2 * n;
    let l = lwe + 1;
    let k = program.gates.len();
    let num_luts = program.lut_catalog.len();
    let role0 = &bundle.roles()[0];
    let role2 = &bundle.roles()[2];
    let width = role0.width();
    let zk_mode = <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::is_zk_blinding(role0);
    let acc_shape = acc::Shape::new(n, lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();

    if server_comm.num_private_inputs != program.num_private_inputs
        || server_comm.num_gates != k
        || server_comm.lut_catalog_len != num_luts
        || (program.num_private_inputs > 0
            && server_comm.plaintext_modulus != program.plaintext_modulus)
    {
        return Err(error("server_comm metadata mismatch with PrivateCircuitZeroWireProgram"));
    }
    for (g, gate) in program.gates.iter().enumerate() {
        if let GateLutSpec::Public(u) = gate.lut_spec {
            if server_comm.witness.gate_lut_ids[g] != u {
                return Err(error("server_comm gate_lut_id disagrees with Public(u) gate"));
            }
        }
    }

    let (b_pub, a_edges) = extract_private_circuit_dag(program, lwe, n)?;
    let priv_vars = server_comm.priv_vars;
    let priv_half = 1usize << priv_vars;
    let (w_vars, dom_vars) = priv_wire_domain_vars(k, lwe, n, num_luts, priv_half, zk_mode);
    let m_pad = 1usize << w_vars;
    let dom_len = 1usize << dom_vars;
    let wire_lp = build_wire_lift_params::<F, EF>(role0, dom_vars, zk_mode)?;

    if gate_outputs.len() != k || gate_outputs.iter().any(|(a, _)| a.len() != lwe) {
        return Err(error("private circuit zero-wire gate_outputs dimension mismatch"));
    }
    for (&og, expected_out) in program.output_gates.iter().zip(&program.outputs) {
        if og >= k || gate_outputs[og] != *expected_out {
            return Err(error("private circuit zero-wire public output mismatch"));
        }
    }

    // Resolve concrete gate statements (only known to prover!).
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
        let lut_u = server_comm.witness.gate_lut_ids[g];
        stmts.push(GeneralPbsStatement {
            input_a: in_ct[base..base + lwe].to_vec(),
            input_b: in_ct[base + lwe],
            lut: program.lut_catalog[lut_u].clone(),
            output_a: out_ct_flat[base..base + lwe].to_vec(),
            output_b: out_ct_flat[base + lwe],
        });
    }

    // Phase A: Build `W_1` (28 columns in `W1_TABLES = 2` LiftWHIR trees!).
    let mut w1_rows: Vec<Vec<F>> = (0..W1_PRIV_COLS)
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
    // Populate the 4 server-private columns in `W_1` (`24..28`):
    for g in 0..k {
        let b_idx = g * l + lwe;
        w1_rows[COL_LUT_ID][b_idx] = u64_to_f::<F>(server_comm.witness.gate_lut_ids[g] as u64);
        w1_rows[COL_PRIV_B_SHIFT][b_idx] = priv_b_shifts[g];
    }
    for (i, &mv) in server_comm.witness.private_primary_inputs.iter().enumerate() {
        w1_rows[COL_PRIV_M][i] = u8_f[mv as usize];
    }
    for j in 0..priv_half {
        w1_rows[COL_PRIV_BLIND][j] = server_comm.s_hat[priv_half + j];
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

    // Shared parent transcript absorbs `server_comm.root()`, `program`, and `w1_comms` BEFORE `v18`!
    let server_comm_root = server_comm.root();
    let mut trans = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    trans.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    trans.append_message(
        b"HasteBoots Wave-12 Private-Circuit Zero-Wire v18",
        &(
            profile_id,
            H::SUITE_ID,
            k as u64,
            lwe as u64,
            n as u64,
            zk_mode,
            &server_comm_root,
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
        b"HasteBoots Wave-12 Private-Circuit v18 overrides",
        &(&init_ntt_at_q, &init_b0_at_q, &delta_at_q, &ks_target_at_q),
    );

    // Phase C: Build `T_rot` (`M` rows) & `T_init` (`U * M` rows) from `mono_query`!
    let c_vars = (n / width).ilog2() as usize;
    let q_poly = &mono_query[..c_vars];
    let delta_rows_table = mono::eval_all_delta_rows::<F>(n, width, q_poly).map_err(convert)?;
    let (init_ntt_table, init_b0_table) =
        build_init_lookup_tables::<F>(&program.lut_catalog, n, width, q_poly)?;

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
        let tidx = server_comm.witness.gate_lut_ids[g] * m + rots_usize[b_idx];
        let irow = &init_ntt_table[tidx];
        for lane in 0..width {
            wval_rows[lane][b_idx] = irow[lane];
        }
        wval_rows[width][b_idx] = init_b0_table[tidx];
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
    trans.append_message(b"HasteBoots Wave-12 Private-Circuit W_val comms", &wval_comms);

    let mut ext_seed = [0u8; 64];
    trans.get_challenge_bytes(b"HasteBoots Wave-12 Private-Circuit ext seed", &mut ext_seed);
    let mut ext_trans = Transcript::<EF>::new_direct_extension::<F>();
    ext_trans.append_message(
        b"HasteBoots Wave-12 Private-Circuit ext bind",
        &ext_seed.as_slice(),
    );

    let alpha_rot = ext_trans.get_challenge(b"priv-zw alpha_rot");
    let alpha_init = ext_trans.get_challenge(b"priv-zw alpha_init");
    let zeta_b = ext_trans.get_challenge(b"priv-zw zeta_b");
    let zeta_r = ext_trans.get_challenge(b"priv-zw zeta_r");
    let zeta_i = ext_trans.get_challenge(b"priv-zw zeta_i");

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
    for u in 0..num_luts {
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
    let mut m_init_cnt = vec![0u64; num_luts * m];

    let mut h_byte_ef: Vec<Vec<EF>> = (0..NUM_BYTE_PAIRS_PRIV)
        .map(|_| vec![EF::zero(); dom_len])
        .collect();
    let mut h_bt_ef = vec![EF::zero(); dom_len];
    let mut h_rot_w_ef = vec![EF::zero(); dom_len];
    let mut h_rot_t_ef = vec![EF::zero(); dom_len];
    let mut h_init_w_ef = vec![EF::zero(); dom_len];
    let mut h_init_t_ef = vec![EF::zero(); dom_len];
    let mut m_byte_col = vec![F::zero(); dom_len];
    let mut m_rot_col = vec![F::zero(); dom_len];
    let mut m_init_col = vec![F::zero(); dom_len];

    let zb_den: Vec<EF> = (0..256).map(|b| zeta_b - EF::from_base(u8_f[b])).collect();
    let inv_zb = batch_invert_ef(&zb_den);
    let zr_den: Vec<EF> = (0..m).map(|t| zeta_r - t_rot_ef[t]).collect();
    let inv_t_rot = batch_invert_ef(&zr_den);
    let zi_den: Vec<EF> = (0..num_luts * m)
        .map(|tidx| zeta_i - t_init_ef[tidx])
        .collect();
    let inv_t_init = batch_invert_ef(&zi_den);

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

        for p in 0..NUM_BYTE_PAIRS_PRIV {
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
        let tidx = server_comm.witness.gate_lut_ids[g] * m + rots_usize[b_idx];
        m_init_cnt[tidx] += 1;
        h_init_w_ef[b_idx] = inv_t_init[tidx];
    }
    for t in 0..m {
        m_rot_col[t] = u64_to_f::<F>(m_rot_cnt[t]);
        h_rot_t_ef[t] = EF::from_base(m_rot_col[t]) * inv_t_rot[t];
    }
    for tidx in 0..num_luts * m {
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

    let mut wlu_rows: Vec<Vec<F>> = Vec::with_capacity(NUM_LU_EF_COLS_PRIV * EF::D + 3);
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
    ext_trans.append_message(b"HasteBoots Wave-12 Private-Circuit W_lu comms", &wlu_comms);

    // Sample random evaluation point `(rho_priv, rho_b)` (`rho_b != 0`) for `server_comm`!
    let rho_priv: Vec<EF> = (0..priv_vars)
        .map(|_| ext_trans.get_challenge(b"priv-zw rho_priv"))
        .collect();
    let mut rho_b = ext_trans.get_challenge(b"priv-zw rho_b");
    if rho_b.is_zero() {
        rho_b = EF::one();
    }
    let mut rho_full = rho_priv.clone();
    rho_full.push(rho_b);
    let eq_srv_full = whir::build_eq_table(&rho_full);
    let mut v_srv = EF::zero();
    for (&sv, &w) in server_comm.s_hat.iter().zip(eq_srv_full.iter()) {
        v_srv += w * EF::from_base(sv);
    }
    ext_trans.append_message(b"HasteBoots Wave-12 Private-Circuit v_srv", &v_srv);
    let srv_opening = whir::prove_zk::<F, EF, H, R>(
        &server_comm.params_zk,
        &mut ext_trans,
        &server_comm.state,
        &eq_srv_full,
        v_srv,
        rng,
    )
    .map_err(convert)?;

    // Sample sumcheck challenges!
    let r_sc: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-zw r_sc"))
        .collect();
    let r_wire: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-zw r_wire"))
        .collect();
    let r_out = ext_trans.get_challenge(b"priv-zw r_out");
    let r_shift = ext_trans.get_challenge(b"priv-zw r_shift");
    let r_pub_lut = ext_trans.get_challenge(b"priv-zw r_pub_lut");
    let betas: Vec<EF> = (0..(6 + NUM_BYTE_PAIRS_PRIV + 5))
        .map(|_| ext_trans.get_challenge(b"priv-zw beta"))
        .collect();
    let gamma_lin: Vec<EF> = (0..12)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_lin"))
        .collect();
    let gamma_delta: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_delta"))
        .collect();
    let gamma_init_ntt: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_init_ntt"))
        .collect();
    let gamma_init_b0: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_init_b0"))
        .collect();
    let gamma_ks: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_ks"))
        .collect();
    let gamma_lu = [gamma_lin[6], gamma_lin[7], gamma_lin[8]];

    let (
        w_out_ct_lo,
        w_in_a_lo,
        w_lut_id_lo,
        w_priv_b_shift_lo,
        w_priv_m_lo,
        w_priv_blind_lo,
        w_val_lo,
        w_val_b0_lo,
        target_comb,
    ) = build_private_circuit_linear_weights::<F, EF>(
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
        &q_fin_gate,
        &ks_ext_query,
        &init_ntt_at_q,
        &init_b0_at_q,
        &delta_at_q,
        &ks_target_at_q,
        &r_wire,
        r_out,
        r_shift,
        r_pub_lut,
        &rho_priv,
        rho_b,
        v_srv,
        &gamma_lin,
        &gamma_delta,
        &gamma_init_ntt,
        &gamma_init_b0,
        &gamma_ks,
    )?;

    // Optional CFS17 degree-4 ZK mask committed BEFORE sumcheck rounds!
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
            b"HasteBoots Wave-12 Private-Circuit ZK mask",
            &(&mask_comm, &mask_sum),
        );
        zk_mask_state = Some((mask_params, mask_st, mask_comm, c0, mask_coeffs, mask_sum));
        target_comb + mask_sum
    } else {
        target_comb
    };

    // Prepare mutable EF fold buffers:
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

    let pad_ef = |src: &[EF]| -> Vec<EF> {
        let mut v = vec![EF::zero(); dom_len];
        v[..src.len()].copy_from_slice(src);
        v
    };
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
    let mut cur_t_init = pad_ef(&t_init_ef);
    let mut cur_mask_init = vec![EF::zero(); dom_len];
    for idx in 0..num_luts * m {
        cur_mask_init[idx] = EF::one();
    }
    let mut cur_w_out_ct = pad_ef(&w_out_ct_lo);
    let mut cur_w_in_a = pad_ef(&w_in_a_lo);
    let mut cur_w_lut_id = pad_ef(&w_lut_id_lo);
    let mut cur_w_priv_b_shift = pad_ef(&w_priv_b_shift_lo);
    let mut cur_w_priv_m = pad_ef(&w_priv_m_lo);
    let mut cur_w_priv_blind = pad_ef(&w_priv_blind_lo);
    let mut cur_w_val: Vec<Vec<EF>> = w_val_lo.iter().map(|s| pad_ef(s)).collect();
    let mut cur_w_val_b0 = pad_ef(&w_val_b0_lo);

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
                        [EF::zero(); W1_PRIV_COLS],
                        [EF::zero(); W1_PRIV_COLS],
                        vec![EF::zero(); width + 1],
                        vec![EF::zero(); width + 1],
                        [EF::zero(); NUM_BYTE_PAIRS_PRIV],
                        [EF::zero(); NUM_BYTE_PAIRS_PRIV],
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
                    for c in 0..W1_PRIV_COLS {
                        let v0 = cur_w1[c][i0];
                        w1_pt[c] = v0;
                        w1_dv[c] = cur_w1[c][i1] - v0;
                    }
                    for c in 0..width + 1 {
                        let v0 = cur_wval[c][i0];
                        wval_pt[c] = v0;
                        wval_dv[c] = cur_wval[c][i1] - v0;
                    }
                    for p in 0..NUM_BYTE_PAIRS_PRIV {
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
                    let mut w_lut_id_v = cur_w_lut_id[i0];
                    let w_lut_id_d = cur_w_lut_id[i1] - w_lut_id_v;
                    let mut w_priv_b_shift_v = cur_w_priv_b_shift[i0];
                    let w_priv_b_shift_d = cur_w_priv_b_shift[i1] - w_priv_b_shift_v;
                    let mut w_priv_m_v = cur_w_priv_m[i0];
                    let w_priv_m_d = cur_w_priv_m[i1] - w_priv_m_v;
                    let mut w_priv_blind_v = cur_w_priv_blind[i0];
                    let w_priv_blind_d = cur_w_priv_blind[i1] - w_priv_blind_v;
                    let mut w_val_b0_v = cur_w_val_b0[i0];
                    let w_val_b0_d = cur_w_val_b0[i1] - w_val_b0_v;

                    for t_idx in 0..5 {
                        acc[t_idx] += eval_private_circuit_integrand::<F, EF>(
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
                            t_rot_v,
                            mask_rot_v,
                            t_init_v,
                            mask_init_v,
                            w_out_ct_v,
                            w_in_a_v,
                            w_lut_id_v,
                            w_priv_b_shift_v,
                            w_priv_m_v,
                            w_priv_blind_v,
                            &w_val_pt,
                            w_val_b0_v,
                            &consts,
                            m_ef,
                            rot_lo_shift,
                            rot_hi_shift,
                            c0_hi_shift,
                            priv_m_shift,
                            alpha_rot,
                            alpha_init,
                            zeta_b,
                            zeta_r,
                            zeta_i,
                            &betas,
                            &gamma_lu,
                        );
                        if t_idx < 4 {
                            for c in 0..W1_PRIV_COLS {
                                w1_pt[c] += w1_dv[c];
                            }
                            for c in 0..width + 1 {
                                wval_pt[c] += wval_dv[c];
                            }
                            for p in 0..NUM_BYTE_PAIRS_PRIV {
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
                            t_rot_v += t_rot_d;
                            mask_rot_v += mask_rot_d;
                            t_init_v += t_init_d;
                            mask_init_v += mask_init_d;
                            w_out_ct_v += w_out_ct_d;
                            w_in_a_v += w_in_a_d;
                            w_lut_id_v += w_lut_id_d;
                            w_priv_b_shift_v += w_priv_b_shift_d;
                            w_priv_m_v += w_priv_m_d;
                            w_priv_blind_v += w_priv_blind_d;
                            w_val_b0_v += w_val_b0_d;
                        }
                    }
                    (
                        acc, w1_pt, w1_dv, wval_pt, wval_dv, hb_pt, hb_dv, w_val_pt, w_val_dv,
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
            return Err(error("private circuit zero-wire sumcheck initial sum mismatch"));
        }
        ext_trans.append_message(b"priv-zw sc round", &round_evals);
        let r = ext_trans.get_challenge(b"priv-zw sc r");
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
            &mut cur_t_rot,
            &mut cur_mask_rot,
            &mut cur_t_init,
            &mut cur_mask_init,
            &mut cur_w_out_ct,
            &mut cur_w_in_a,
            &mut cur_w_lut_id,
            &mut cur_w_priv_b_shift,
            &mut cur_w_priv_m,
            &mut cur_w_priv_blind,
            &mut cur_w_val_b0,
        ]
        .into_par_iter()
        .for_each(fold_in_place);
        cur_len = half;
    }

    let zk_mask = if let Some((mask_params, mask_st, mask_comm, _, _, mask_sum)) = zk_mask_state {
        let mask_at_rho = mask_prefix_acc;
        ext_trans.append_message(b"priv-zw mask_at_rho", &mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"priv-zw gamma_mask");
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
        b"HasteBoots Wave-12 Private-Circuit row_evals",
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

    Ok(PrivateCircuitZeroWireV18Proof {
        server_comm_root,
        v_srv,
        srv_opening,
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

/// Convenience wrapper accepting `Vec<PBSTrace<F>>` and streaming into `PrivateCircuitZeroWireV18Proof`.
#[allow(clippy::too_many_arguments)]
pub fn prove_private_circuit_v18_zero_wire_consuming<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    program: &PrivateCircuitZeroWireProgram<F>,
    server_comm: &ServerPrivateCircuitCommitment<F, EF, H>,
    gate_outputs: Vec<(Vec<F>, F)>,
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrivateCircuitZeroWireV18Proof<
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
    prove_private_circuit_v18_zero_wire_from_streamed::<F, EF, H, R>(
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

/// Verify a Wave-12 **Zero-Wire Private-Circuit** proof (verifies against `expected_server_root`,
/// public `program.client_inputs`, public `program.lut_catalog`, and public `program.outputs`
/// with 0 bytes of internal wires, server primary inputs, or private gate kinds!).
pub fn verify_private_circuit_v18_zero_wire_with_hash<F, EF, H>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &classical::VerifierSetup<H::Output>,
    program: &PrivateCircuitZeroWireProgram<F>,
    expected_server_root: Option<&H::Output>,
    proof: &PrivateCircuitZeroWireV18Proof<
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
        return Err(error("private circuit zero-wire profile_id or hash suite mismatch"));
    }
    if let Some(exp) = expected_server_root {
        if &proof.server_comm_root != exp {
            return Err(error("private circuit zero-wire server_comm_root mismatch"));
        }
    }
    let cfg = &setup.inner_ref().config;
    let lwe = cfg.lwe;
    let n = cfg.n;
    let m = 2 * n;
    let l = lwe + 1;
    let k = program.gates.len();
    let num_luts = program.lut_catalog.len();
    let role0 = &bundle.roles()[0];
    let role2 = &bundle.roles()[2];
    let width = role0.width();
    let zk_mode = <MwWhirParams<F, EF> as CanonicalPcs<F, H>>::is_zk_blinding(role0);
    let acc_shape = acc::Shape::new(n, lwe).map_err(convert)?;
    let padded_rounds = acc_shape.padded_rounds();

    let (b_pub, a_edges) = extract_private_circuit_dag(program, lwe, n)?;
    let priv_vars = priv_comm_vars(program.num_private_inputs, k);
    let priv_half = 1usize << priv_vars;
    let (w_vars, dom_vars) = priv_wire_domain_vars(k, lwe, n, num_luts, priv_half, zk_mode);
    let m_pad = 1usize << w_vars;
    let wire_lp = build_wire_lift_params::<F, EF>(role0, dom_vars, zk_mode)?;

    let wval_tables = (width + 1 + WIRE_TABLE_ROWS - 1) / WIRE_TABLE_ROWS;
    let wlu_rows_cnt = NUM_LU_EF_COLS_PRIV * EF::D + 3;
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
        return Err(error("private circuit zero-wire proof dimensions mismatch"));
    }

    let mut trans = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    trans.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    trans.append_message(
        b"HasteBoots Wave-12 Private-Circuit Zero-Wire v18",
        &(
            profile_id,
            H::SUITE_ID,
            k as u64,
            lwe as u64,
            n as u64,
            zk_mode,
            &proof.server_comm_root,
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
        b"HasteBoots Wave-12 Private-Circuit v18 overrides",
        &(
            &proof.init_ntt_at_q,
            &proof.init_b0_at_q,
            &proof.delta_at_q,
            &proof.ks_target_at_q,
        ),
    );
    trans.append_message(
        b"HasteBoots Wave-12 Private-Circuit W_val comms",
        &proof.wval_comms,
    );

    let mut ext_seed = [0u8; 64];
    trans.get_challenge_bytes(b"HasteBoots Wave-12 Private-Circuit ext seed", &mut ext_seed);
    let mut ext_trans = Transcript::<EF>::new_direct_extension::<F>();
    ext_trans.append_message(
        b"HasteBoots Wave-12 Private-Circuit ext bind",
        &ext_seed.as_slice(),
    );

    let alpha_rot = ext_trans.get_challenge(b"priv-zw alpha_rot");
    let alpha_init = ext_trans.get_challenge(b"priv-zw alpha_init");
    let zeta_b = ext_trans.get_challenge(b"priv-zw zeta_b");
    let zeta_r = ext_trans.get_challenge(b"priv-zw zeta_r");
    let zeta_i = ext_trans.get_challenge(b"priv-zw zeta_i");

    ext_trans.append_message(
        b"HasteBoots Wave-12 Private-Circuit W_lu comms",
        &proof.wlu_comms,
    );

    // Verify Shamir-safe ZK-WHIR opening of `server_comm_root` at `(rho_priv, rho_b)`!
    let rho_priv: Vec<EF> = (0..priv_vars)
        .map(|_| ext_trans.get_challenge(b"priv-zw rho_priv"))
        .collect();
    let mut rho_b = ext_trans.get_challenge(b"priv-zw rho_b");
    if rho_b.is_zero() {
        rho_b = EF::one();
    }
    let mut rho_full = rho_priv.clone();
    rho_full.push(rho_b);
    ext_trans.append_message(b"HasteBoots Wave-12 Private-Circuit v_srv", &proof.v_srv);
    let srv_params_zk = priv_comm_zk_params::<F, EF>(role2, priv_vars)?;
    let srv_comm = WhirCommitment {
        root: proof.server_comm_root.clone(),
    };
    whir::verify_zk::<F, EF, H, _>(
        &srv_params_zk,
        &mut ext_trans,
        &srv_comm,
        priv_vars + 1,
        proof.v_srv,
        &proof.srv_opening,
        |pt| {
            let mut eq = EF::one();
            for (&a, &b) in rho_full.iter().zip(pt.iter()) {
                eq *= (EF::one() - a) * (EF::one() - b) + a * b;
            }
            Ok(eq)
        },
    )
    .map_err(convert)?;

    let r_sc: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-zw r_sc"))
        .collect();
    let r_wire: Vec<EF> = (0..w_vars)
        .map(|_| ext_trans.get_challenge(b"priv-zw r_wire"))
        .collect();
    let r_out = ext_trans.get_challenge(b"priv-zw r_out");
    let r_shift = ext_trans.get_challenge(b"priv-zw r_shift");
    let r_pub_lut = ext_trans.get_challenge(b"priv-zw r_pub_lut");
    let betas: Vec<EF> = (0..(6 + NUM_BYTE_PAIRS_PRIV + 5))
        .map(|_| ext_trans.get_challenge(b"priv-zw beta"))
        .collect();
    let gamma_lin: Vec<EF> = (0..12)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_lin"))
        .collect();
    let gamma_delta: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_delta"))
        .collect();
    let gamma_init_ntt: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_init_ntt"))
        .collect();
    let gamma_init_b0: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_init_b0"))
        .collect();
    let gamma_ks: Vec<EF> = (0..width)
        .map(|_| ext_trans.get_challenge(b"priv-zw gamma_ks"))
        .collect();
    let gamma_lu = [gamma_lin[6], gamma_lin[7], gamma_lin[8]];

    let (
        w_out_ct_lo,
        w_in_a_lo,
        w_lut_id_lo,
        w_priv_b_shift_lo,
        w_priv_m_lo,
        w_priv_blind_lo,
        w_val_lo,
        w_val_b0_lo,
        target_comb,
    ) = build_private_circuit_linear_weights::<F, EF>(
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
        &q_fin_gate,
        &ks_ext_query,
        &proof.init_ntt_at_q,
        &proof.init_b0_at_q,
        &proof.delta_at_q,
        &proof.ks_target_at_q,
        &r_wire,
        r_out,
        r_shift,
        r_pub_lut,
        &rho_priv,
        rho_b,
        proof.v_srv,
        &gamma_lin,
        &gamma_delta,
        &gamma_init_ntt,
        &gamma_init_b0,
        &gamma_ks,
    )?;

    let mut expected_sum = match (&proof.zk_mask, zk_mode) {
        (Some(zm), true) => {
            ext_trans.append_message(
                b"HasteBoots Wave-12 Private-Circuit ZK mask",
                &(&zm.mask_comm, &zm.mask_sum),
            );
            target_comb + zm.mask_sum
        }
        (None, false) => target_comb,
        _ => return Err(error("private circuit zero-wire ZK mask presence mismatch")),
    };

    let mut rho_sc = Vec::with_capacity(dom_vars);
    for round_evals in &proof.sumcheck_rounds {
        if round_evals[0] + round_evals[1] != expected_sum {
            return Err(error("private circuit zero-wire sumcheck round consistency failed"));
        }
        ext_trans.append_message(b"priv-zw sc round", round_evals);
        let r = ext_trans.get_challenge(b"priv-zw sc r");
        expected_sum = eval_deg4_lagrange(round_evals, r);
        rho_sc.push(r);
    }

    let mask_at_rho = if let Some(zm) = &proof.zk_mask {
        let m_vars = mask_logical_vars_deg4(dom_vars, EF::D);
        let mask_params = mask_zk_params::<F, EF>(role2, m_vars)?;
        ext_trans.append_message(b"priv-zw mask_at_rho", &zm.mask_at_rho);
        let gamma_mask = ext_trans.get_challenge(b"priv-zw gamma_mask");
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
    let mut w1_eval = [EF::zero(); W1_PRIV_COLS];
    for c in 0..W1_PRIV_COLS {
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
    let mut h_byte_eval = [EF::zero(); NUM_BYTE_PAIRS_PRIV];
    for p in 0..NUM_BYTE_PAIRS_PRIV {
        h_byte_eval[p] = reconstruct_ef(p);
    }
    let h_bt_eval = reconstruct_ef(NUM_BYTE_PAIRS_PRIV);
    let h_rot_w_eval = reconstruct_ef(NUM_BYTE_PAIRS_PRIV + 1);
    let h_rot_t_eval = reconstruct_ef(NUM_BYTE_PAIRS_PRIV + 2);
    let h_init_w_eval = reconstruct_ef(NUM_BYTE_PAIRS_PRIV + 3);
    let h_init_t_eval = reconstruct_ef(NUM_BYTE_PAIRS_PRIV + 4);
    let m_base = NUM_LU_EF_COLS_PRIV * EF::D;
    let m_byte_eval = flat_row(wlu_start, m_base);
    let m_rot_eval = flat_row(wlu_start, m_base + 1);
    let m_init_eval = flat_row(wlu_start, m_base + 2);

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
    let (init_ntt_table, init_b0_table) =
        build_init_lookup_tables::<F>(&program.lut_catalog, n, width, q_poly)?;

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
    for u in 0..num_luts {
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
    let w_lut_id_v = dot_lo(&w_lut_id_lo);
    let w_priv_b_shift_v = dot_lo(&w_priv_b_shift_lo);
    let w_priv_m_v = dot_lo(&w_priv_m_lo);
    let w_priv_blind_v = dot_lo(&w_priv_blind_lo);
    let w_val_v: Vec<EF> = w_val_lo.iter().map(|v| dot_lo(v)).collect();
    let w_val_b0_v = dot_lo(&w_val_b0_lo);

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

    let terminal = eval_private_circuit_integrand::<F, EF>(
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
        t_rot_v,
        mask_rot_v,
        t_init_v,
        mask_init_v,
        w_out_ct_v,
        w_in_a_v,
        w_lut_id_v,
        w_priv_b_shift_v,
        w_priv_m_v,
        w_priv_blind_v,
        &w_val_v,
        w_val_b0_v,
        &consts,
        m_ef,
        rot_lo_shift,
        rot_hi_shift,
        c0_hi_shift,
        priv_m_shift,
        alpha_rot,
        alpha_init,
        zeta_b,
        zeta_r,
        zeta_i,
        &betas,
        &gamma_lu,
    ) + mask_at_rho;

    if terminal != expected_sum {
        return Err(error("private circuit zero-wire sumcheck terminal verification failed"));
    }

    let all_comms: Vec<WhirCommitment<H::Output>> = proof
        .w1_comms
        .iter()
        .chain(proof.wval_comms.iter())
        .chain(proof.wlu_comms.iter())
        .cloned()
        .collect();
    ext_trans.append_message(
        b"HasteBoots Wave-12 Private-Circuit row_evals",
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
