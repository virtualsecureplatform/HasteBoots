//! Wave-11 Server-Private Plaintext-Input ZKP for Protocol-18/19 (`v18 --zk --batchfold --beep`):
//!
//! Enables verifiable TFHE PBS where the client supplies encrypted ciphertext(s) `(input_a, input_b)`
//! and the server supplies **private plaintext input(s)** `m_g ∈ {0, ..., p - 1}` (either additive
//! plaintext `b_total = input_b + Δ · m_g` or private LUT selection `LUT_{m_g}`) **without ever
//! revealing `m_g`, the chosen initial accumulator, or any intermediate witness values**!
//!
//! Security & Zero-Knowledge guarantees (strictly `pow_bits = 0`, zero MCA, BEEP `m = 5`):
//! - Server commits its one-hot selector matrix `S[k, g] ∈ {0, 1}` padded with a uniform random
//!   blinding half `S_hat(x, 1) = R_sel(x)` inside a Shamir-safe ZK-WHIR commitment `sel_root`
//!   (can be pre-committed ONCE offline via `preprocess_server_plaintexts` and reused!).
//! - Degree-3 CFS17/HyperPlonk ZK-masked sumcheck proves Booleanity `S(x) * (1 - S(x)) = 0` over
//!   `{0,1}^{sel_vars}` with `s_hat_at_rho = S_hat(rho_x, rho_b)` 100% uniform even for `K = 1`!
//! - A single batched Shamir-safe `whir::prove_zk` opening of `sel_root` simultaneously proves:
//!   1. `⟨eq(rho_bool, rho_b), S_hat⟩ == s_hat_at_rho`,
//!   2. One-hotness `sum_{k=0}^{p-1} S(k, g) == 1` for every `g ∈ 0..K`,
//!   3. Exact linear binding of `init_ntt_at_q` (used by `v18` Prefix-Monomial) to `S`,
//!   4. Exact linear binding of `init_b0_at_q` (used by `v18` Zero-Acc) to `S`.
use super::*;
use algebra::{AbstractExtensionField, Field, NTTField, matrix_weighted::MatrixPair};
use helper::{FiatShamirTranscript, Transcript};
use pcs::{
    classical_profile::ProfileParameters,
    matrix_weighted::whir::Parameters as MwWhirParams,
    utils::hash::{Digest512, Hash},
    whir::{self, Commitment as WhirCommitment, Parameters as WhirParams, ZkProof, ZkState},
};
use rand::{CryptoRng, Rng};
use serde::{Deserialize, Serialize};
use trace::pbs_trace::PBSTrace;

/// Public per-gate statement when the server holds a **private plaintext input** `m_g ∈ {0..p-1}`:
/// `input_a` (client LWE mask, unaffected by noiseless server plaintext `a_srv = 0`),
/// `candidate_initials` (`p >= 2` public candidate initial accumulators `T_{g, 0..p}`, each `2 * N`
/// with lower half `0`), and public output ciphertext `(output_a, output_b)`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivatePlaintextGate<F> {
    pub input_a: Vec<F>,
    pub candidate_initials: Vec<Vec<F>>,
    pub output_a: Vec<F>,
    pub output_b: F,
}

impl<F: NTTField> PrivatePlaintextGate<F> {
    /// Construct a gate where the server adds a private plaintext `m_g ∈ {0, ..., p - 1}`
    /// (scaled by `delta`, e.g., `Δ = q / (2p)` or `q / p`) to public client ciphertext
    /// `(input_a, input_b)` before applying public `lut`.
    pub fn from_additive_plaintext(
        input_a: Vec<F>,
        input_b: F,
        lut: &[F],
        delta: F,
        plaintext_modulus: usize,
        output_a: Vec<F>,
        output_b: F,
    ) -> Result<Self, Error> {
        if plaintext_modulus < 2 {
            return Err(error("private plaintext_modulus must be >= 2"));
        }
        let mut candidate_initials = Vec::with_capacity(plaintext_modulus);
        let mut shift = F::zero();
        for _ in 0..plaintext_modulus {
            let init = mono::initial_accumulator(lut, input_b + shift).map_err(convert)?;
            candidate_initials.push(init);
            shift += delta;
        }
        Ok(Self {
            input_a,
            candidate_initials,
            output_a,
            output_b,
        })
    }

    /// Construct a gate where the server's private plaintext `m_g ∈ {0, ..., p - 1}` selects
    /// which public candidate LUT `candidate_luts[m_g]` is applied to client `(input_a, input_b)`.
    pub fn from_candidate_luts(
        input_a: Vec<F>,
        input_b: F,
        candidate_luts: &[Vec<F>],
        output_a: Vec<F>,
        output_b: F,
    ) -> Result<Self, Error> {
        if candidate_luts.len() < 2 {
            return Err(error("private plaintext candidate_luts must have len >= 2"));
        }
        let candidate_initials = candidate_luts
            .iter()
            .map(|lut| mono::initial_accumulator(lut, input_b).map_err(convert))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            input_a,
            candidate_initials,
            output_a,
            output_b,
        })
    }
}

/// Reusable offline ZK-hiding server commitment to private plaintext inputs `m_0..m_{K-1} ∈ {0..p-1}`.
pub struct ServerPlaintextCommitment<F, EF, H>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
    H: Hash + Send + Sync,
{
    num_gates: usize,
    plaintext_modulus: usize,
    sel_vars: usize,
    params_zk: WhirParams<F, EF>,
    comm: WhirCommitment<H::Output>,
    state: ZkState<F, H>,
    s_hat: Vec<F>,
    plaintexts: Vec<usize>,
}

impl<F, EF, H> ServerPlaintextCommitment<F, EF, H>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    /// Public hiding Merkle commitment root (can be published before client queries arrive!).
    pub fn root(&self) -> H::Output {
        self.comm.root
    }

    pub fn num_gates(&self) -> usize {
        self.num_gates
    }

    pub fn plaintext_modulus(&self) -> usize {
        self.plaintext_modulus
    }
}

/// Zero-knowledge selector proof binding `sel_root` to valid one-hot plaintexts `m_g ∈ 0..p`
/// and to the exact `(init_ntt_at_q, init_b0_at_q)` evaluations used inside `v18`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivatePlaintextSelectorProof<F: Field, EF: Field, O = Digest512> {
    pub sel_root: O,
    pub mask_root: O,
    pub mask_sum: EF,
    /// `sel_vars + 1` rounds of degree-3 CFS17/HyperPlonk masked sumcheck `[c0, c2, c3]`.
    pub bool_sumcheck: Vec<[EF; 3]>,
    /// Perfectly uniform blinded evaluation `S_hat(rho_x, rho_b)` (`b = 1` half is uniform random!).
    pub s_hat_at_rho: EF,
    pub mask_eval: EF,
    pub init_ntt_at_q: Vec<F>,
    pub init_b0_at_q: Vec<F>,
    pub sel_opening: ZkProof<F, EF, O>,
    pub mask_opening: ZkProof<F, EF, O>,
}

/// Complete Wave-11 **Protocol-18/19 Server-Private Plaintext-Input ZKP** proof!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrivatePlaintextV18Proof<F: Field, EF: Field, S, B, M, O = Digest512> {
    pub v18_proof: super::classical::HypercubeVirtualGkrProof<F, EF, S, B, M, O>,
    pub selector_proof: PrivatePlaintextSelectorProof<F, EF, O>,
}

fn selector_logical_vars(num_gates: usize, plaintext_modulus: usize) -> usize {
    let k_pad = num_gates.next_power_of_two();
    let p_pad = plaintext_modulus.next_power_of_two();
    let m = (k_pad * p_pad).ilog2() as usize;
    m.max(4)
}

fn selector_zk_params<F, EF>(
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
        let wa = r + gamma * pow2_nm1;
        let wb = r2 + gamma * pow2_nm1;
        let wd = r3 + gamma * pow2_nm1;
        let a_off = (1 + 3 * i) * EF::D;
        let b_off = (2 + 3 * i) * EF::D;
        let d_off = (3 + 3 * i) * EF::D;
        for d in 0..EF::D {
            let basis = EF::monomial(d);
            w[a_off + d] = wa * basis;
            w[b_off + d] = wb * basis;
            w[d_off + d] = wd * basis;
        }
    }
    w
}

fn eval_mle_at_ext<EF: Field>(table: &[EF], point: &[EF]) -> EF {
    let eq = whir::build_eq_table(point);
    table
        .iter()
        .zip(eq.iter())
        .fold(EF::zero(), |acc, (&a, &b)| acc + a * b)
}

fn eval_b0_gate_contribution<F: NTTField>(
    _g_bits: usize,
    width: usize,
    gate_idx: usize,
    b0_val: F,
    q_fin_gate: &[MatrixPair<F>],
) -> Vec<F> {
    let mut u = vec![F::zero(); width];
    u[0] = b0_val;
    for (b, pair) in q_fin_gate.iter().enumerate() {
        let m = if (gate_idx >> b) & 1 == 0 {
            &pair.zero
        } else {
            &pair.one
        };
        let mut next = vec![F::zero(); width];
        m.add_mul(&u, &mut next);
        u = next;
    }
    u
}

/// Offline reusable commitment to server's private plaintext inputs `plaintexts[g] ∈ {0..p-1}`.
pub fn preprocess_server_plaintexts<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    plaintexts: &[usize],
    plaintext_modulus: usize,
    rng: &mut R,
) -> Result<ServerPlaintextCommitment<F, EF, H>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
    R: Rng + CryptoRng,
{
    let num_gates = plaintexts.len();
    if num_gates == 0 || plaintext_modulus < 2 {
        return Err(error("invalid server plaintext count or modulus"));
    }
    for &m in plaintexts {
        if m >= plaintext_modulus {
            return Err(error("server plaintext out of [0, plaintext_modulus) range"));
        }
    }
    let k_pad = num_gates.next_power_of_two();
    let sel_vars = selector_logical_vars(num_gates, plaintext_modulus);
    let half_len = 1usize << sel_vars;
    let full_len = 2 * half_len;
    let mut s_hat = vec![F::zero(); full_len];
    for (g, &m) in plaintexts.iter().enumerate() {
        s_hat[m * k_pad + g] = F::one();
    }
    // Upper half (`b = 1`): uniform random blinding values so `S_hat(rho_x, rho_b)` is 100% uniform!
    for slot in &mut s_hat[half_len..] {
        *slot = F::random(rng);
    }
    let params_zk = selector_zk_params(&bundle.roles()[2], sel_vars + 1)?;
    let (comm, state) = whir::commit_zk::<F, EF, H, R>(&params_zk, &s_hat, rng).map_err(convert)?;
    Ok(ServerPlaintextCommitment {
        num_gates,
        plaintext_modulus,
        sel_vars,
        params_zk,
        comm,
        state,
        s_hat,
        plaintexts: plaintexts.to_vec(),
    })
}

fn build_selector_linear_weights<F, EF>(
    cfg: &Config,
    width: usize,
    gates: &[PrivatePlaintextGate<F>],
    sel_vars: usize,
    mono_query: &[MatrixPair<F>],
    q_fin_gate: &[MatrixPair<F>],
    r_gate: &[EF],
    rho_full: &[EF],
    eta: EF,
) -> Result<(Vec<EF>, EF), Error>
where
    F: NTTField,
    EF: AbstractExtensionField<F>,
{
    let num_gates = gates.len();
    let p = gates[0].candidate_initials.len();
    let k_pad = num_gates.next_power_of_two();
    let g_bits = k_pad.ilog2() as usize;
    let padded_rounds = acc::Shape::new(cfg.n, cfg.lwe)
        .map_err(convert)?
        .padded_rounds();
    let half_len = 1usize << sel_vars;
    let full_len = 2 * half_len;

    // 1. Weight 0: `eq(rho_full)` (all `full_len` entries, binding `s_hat_at_rho`).
    let mut w_comb = whir::build_eq_table(rho_full);
    debug_assert_eq!(w_comb.len(), full_len);

    // 2. Weight 1 (`eta^1`): one-hotness `sum_{g<K} eq(r_gate, g) * sum_{k<p} S(k, g)`.
    let eq_gate = if g_bits == 0 {
        vec![EF::one()]
    } else {
        whir::build_eq_table(r_gate)
    };
    let mut one_hot_expected = EF::zero();
    for g in 0..num_gates {
        one_hot_expected += eq_gate[g];
    }
    let mut eta_pow = eta;
    for g in 0..num_gates {
        let w = eta_pow * eq_gate[g];
        for k in 0..p {
            w_comb[k * k_pad + g] += w;
        }
    }
    eta_pow *= eta;

    // 3. Weights `2..2+width`: `init_ntt_at_q[lane]`.
    let mut ntt_eta = Vec::with_capacity(width);
    for _ in 0..width {
        ntt_eta.push(eta_pow);
        eta_pow *= eta;
    }
    // 4. Weights `2+width..2+2*width`: `init_b0_at_q[lane]`.
    let mut b0_eta = Vec::with_capacity(width);
    for _ in 0..width {
        b0_eta.push(eta_pow);
        eta_pow *= eta;
    }

    for g in 0..num_gates {
        for k in 0..p {
            let init = &gates[g].candidate_initials[k];
            let ntt_c = mono::canonical::hypercube_init_ntt_gate_contribution::<F>(
                cfg.n,
                padded_rounds,
                g_bits,
                width,
                g,
                init,
                mono_query,
            )
            .map_err(convert)?;
            let b0_c = eval_b0_gate_contribution(g_bits, width, g, init[cfg.n], q_fin_gate);
            let mut acc_w = EF::zero();
            for lane in 0..width {
                acc_w += ntt_eta[lane] * EF::from_base(ntt_c[lane])
                    + b0_eta[lane] * EF::from_base(b0_c[lane]);
            }
            w_comb[k * k_pad + g] += acc_w;
        }
    }
    Ok((w_comb, one_hot_expected))
}

/// Prove `K >= 1` TFHE PBS gates with **Server-Private Plaintext Input(s)** under full HVZK
/// (`v18 --zk --batchfold --beep`) from a zero-copy `StreamingV18Witness`!
#[allow(clippy::too_many_arguments)]
pub fn prove_v18_private_plaintext_zk_from_streamed<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &super::classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    gates: &[PrivatePlaintextGate<F>],
    server_comm: &ServerPlaintextCommitment<F, EF, H>,
    streamed: StreamingV18Witness<F>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrivatePlaintextV18Proof<
        F,
        EF,
        pcs::matrix_weighted::whir::Proof<F, EF, H::Output>,
        pcs::matrix_weighted::whir::Proof<F, EF, H::Output>,
        pcs::matrix_weighted::whir::MultiRootProof<F, EF, H::Output>,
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
    let num_gates = gates.len();
    if num_gates == 0 || num_gates != server_comm.num_gates {
        return Err(error("private plaintext gate count mismatch"));
    }
    let p = server_comm.plaintext_modulus;
    let cfg = &setup.inner_ref().verifier().config;
    for gate in gates {
        if gate.candidate_initials.len() != p
            || gate.input_a.len() != cfg.lwe
            || gate.output_a.len() != cfg.lwe
            || gate
                .candidate_initials
                .iter()
                .any(|init| init.len() != 2 * cfg.n || init[..cfg.n].iter().any(|v| !v.is_zero()))
        {
            return Err(error("private plaintext gate shape mismatch"));
        }
    }
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id() || setup.hash_suite() != H::SUITE_ID {
        return Err(error("private plaintext profile or hash suite mismatch"));
    }

    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    transcript.append_message(
        b"HasteBoots v18 private plaintext ZKP header v1",
        &(
            num_gates as u64,
            p as u64,
            server_comm.comm.root,
            gates,
        ),
    );

    let public_input_as: Vec<&[F]> = gates.iter().map(|g| g.input_a.as_slice()).collect();
    let public_outputs: Vec<(&[F], F)> = gates
        .iter()
        .map(|g| (g.output_a.as_slice(), g.output_b))
        .collect();
    let secret_initials: Vec<&[F]> = gates
        .iter()
        .zip(&server_comm.plaintexts)
        .map(|(g, &m)| g.candidate_initials[m].as_slice())
        .collect();

    let (payload, aux, mut parent_trans) = prove_hypercube_v18_streamed_private_init::<
        F,
        EF,
        H,
        MwWhirParams<F, EF>,
        R,
    >(
        &super::classical::parameters(bundle),
        setup.inner_ref(),
        &public_input_as,
        &public_outputs,
        &secret_initials,
        streamed,
        rng,
        stats,
        Some(transcript),
    )?;

    // Build extension-field child transcript bound to `parent_trans` for the CFS17 ZK-masked
    // Booleanity + One-Hotness + Linear Init Binding proof on `server_comm.comm`!
    let mut child_seed = [0u8; 32];
    parent_trans.get_challenge_bytes(
        b"HasteBoots v18 private plaintext sel seed v1",
        &mut child_seed,
    );
    let mut child: Transcript<EF> = Transcript::new_direct_extension::<F>();
    child.append_message(
        b"HasteBoots v18 private plaintext init evals v1",
        &(child_seed, &aux.init_ntt_at_q, &aux.init_b0_at_q),
    );

    let sel_vars = server_comm.sel_vars;
    let n_vars = sel_vars + 1;
    let full_len = 1usize << n_vars;
    let half_len = 1usize << sel_vars;
    let g_bits = num_gates.next_power_of_two().ilog2() as usize;

    let r_bool: Vec<EF> = (0..sel_vars)
        .map(|_| child.get_challenge(b"HasteBoots private plaintext r_bool"))
        .collect();
    let r_gate: Vec<EF> = (0..g_bits)
        .map(|_| child.get_challenge(b"HasteBoots private plaintext r_gate"))
        .collect();

    // 1. Sample CFS17 degree-3 univariate mask `M_sel(Y) = c0 + sum_j (a_j Y_j + b_j Y_j^2 + d_j Y_j^3)`.
    let c0 = EF::random(rng);
    let mut a_c = Vec::with_capacity(n_vars);
    let mut b_c = Vec::with_capacity(n_vars);
    let mut d_c = Vec::with_capacity(n_vars);
    let mut abd_sum = EF::zero();
    for _ in 0..n_vars {
        let a = EF::random(rng);
        let b = EF::random(rng);
        let d = EF::random(rng);
        abd_sum += a + b + d;
        a_c.push(a);
        b_c.push(b);
        d_c.push(d);
    }
    let mut pow2s = Vec::with_capacity(n_vars + 1);
    let mut cur_p2 = EF::one();
    for _ in 0..=n_vars {
        pow2s.push(cur_p2);
        cur_p2 += cur_p2;
    }
    let mask_sum = pow2s[n_vars] * c0 + pow2s[n_vars - 1] * abd_sum;
    let m_vars = mask_logical_vars_deg3(n_vars, EF::D);
    let mut mask_base = vec![F::zero(); 1usize << m_vars];
    for (d, &v) in c0.as_base_slice().iter().enumerate() {
        mask_base[d] = v.canonicalized();
    }
    for i in 0..n_vars {
        let a_off = (1 + 3 * i) * EF::D;
        let b_off = (2 + 3 * i) * EF::D;
        let d_off = (3 + 3 * i) * EF::D;
        for (d, &v) in a_c[i].as_base_slice().iter().enumerate() {
            mask_base[a_off + d] = v.canonicalized();
        }
        for (d, &v) in b_c[i].as_base_slice().iter().enumerate() {
            mask_base[b_off + d] = v.canonicalized();
        }
        for (d, &v) in d_c[i].as_base_slice().iter().enumerate() {
            mask_base[d_off + d] = v.canonicalized();
        }
    }
    let mask_params_zk = selector_zk_params(&bundle.roles()[2], m_vars)?;
    let (mask_comm, mask_state) =
        whir::commit_zk::<F, EF, H, R>(&mask_params_zk, &mask_base, rng).map_err(convert)?;
    child.append_message(
        b"HasteBoots private plaintext mask commit v1",
        &(mask_comm.root, mask_sum, m_vars as u64),
    );
    let alpha: EF = child.get_challenge(b"HasteBoots private plaintext mask alpha");

    // 2. Run degree-3 masked sumcheck for `eq(r_bool, x) * (1 - b) * S_hat(x, b) * (1 - S_hat(x, b)) = 0`.
    let mut w_cur = vec![EF::zero(); full_len];
    let eq_bool = whir::build_eq_table(&r_bool);
    w_cur[..half_len].copy_from_slice(&eq_bool);
    let mut s_cur: Vec<EF> = server_comm.s_hat.iter().copied().map(EF::from_base).collect();

    let two_inv = (EF::one() + EF::one()).inv();
    let mut sum_masked = alpha * mask_sum;
    let mut prefix = c0;
    let mut suffix = abd_sum;
    let mut bool_sumcheck = Vec::with_capacity(n_vars);
    let mut rho_full = Vec::with_capacity(n_vars);

    for step in 0..n_vars {
        let half = w_cur.len() / 2;
        let mut g0 = EF::zero();
        let mut g1 = EF::zero();
        let mut g2 = EF::zero();
        let mut c3 = EF::zero();
        for i in 0..half {
            let w0 = w_cur[2 * i];
            let w1 = w_cur[2 * i + 1];
            let s0 = s_cur[2 * i];
            let s1 = s_cur[2 * i + 1];
            let dw = w1 - w0;
            let ds = s1 - s0;
            let w2 = w1 + dw;
            let s2 = s1 + ds;
            g0 += w0 * s0 * (EF::one() - s0);
            g1 += w1 * s1 * (EF::one() - s1);
            g2 += w2 * s2 * (EF::one() - s2);
            c3 -= dw * ds * ds;
        }
        let h1 = g1 - g0 - c3;
        let eight = EF::from_base(F::from(8usize));
        let h2 = g2 - g0 - eight * c3;
        let c2 = (h2 - h1 - h1) * two_inv;

        suffix -= a_c[step] + b_c[step] + d_c[step];
        let scale = pow2s[n_vars - 1 - step];
        let half_scale = if step + 1 < n_vars {
            pow2s[n_vars - 2 - step]
        } else {
            EF::zero()
        };
        let m_c0 = scale * prefix + half_scale * suffix;
        let m_c2 = scale * b_c[step];
        let m_c3 = scale * d_c[step];

        let poly = [g0 + alpha * m_c0, c2 + alpha * m_c2, c3 + alpha * m_c3];
        child.append_message(
            b"HasteBoots private plaintext sumcheck v1",
            &(step as u64, poly),
        );
        let r_step: EF = child.get_challenge(b"HasteBoots private plaintext rho");
        let mc1 = sum_masked - poly[0] - poly[0] - poly[1] - poly[2];
        sum_masked = poly[0] + r_step * (mc1 + r_step * (poly[1] + r_step * poly[2]));
        prefix += r_step * (a_c[step] + r_step * (b_c[step] + r_step * d_c[step]));
        bool_sumcheck.push(poly);
        rho_full.push(r_step);

        let mut w_next = Vec::with_capacity(half);
        let mut s_next = Vec::with_capacity(half);
        for i in 0..half {
            let w0 = w_cur[2 * i];
            w_next.push(w0 + r_step * (w_cur[2 * i + 1] - w0));
            let s0 = s_cur[2 * i];
            s_next.push(s0 + r_step * (s_cur[2 * i + 1] - s0));
        }
        w_cur = w_next;
        s_cur = s_next;
    }

    let s_hat_at_rho = s_cur[0];
    let mask_eval = prefix;
    if w_cur[0] * s_hat_at_rho * (EF::one() - s_hat_at_rho) + alpha * mask_eval != sum_masked {
        return Err(error("private plaintext Booleanity sumcheck terminal mismatch"));
    }

    child.append_message(
        b"HasteBoots private plaintext terminals v1",
        &(s_hat_at_rho, mask_eval),
    );
    let mask_gamma: EF = child.get_challenge(b"HasteBoots private plaintext mask gamma");
    let w_mask = mask_weights_deg3::<F, EF>(&rho_full, mask_gamma, m_vars);
    let mask_claim = mask_eval + mask_gamma * mask_sum;
    let mask_opening = whir::prove_zk::<F, EF, H, R>(
        &mask_params_zk,
        &mut child,
        &mask_state,
        &w_mask,
        mask_claim,
        rng,
    )
    .map_err(convert)?;

    // 3. Single batched Shamir-safe ZK-WHIR opening of `server_comm.comm` for ALL linear claims!
    let eta: EF = child.get_challenge(b"HasteBoots private plaintext sel eta");
    let width = bundle.roles()[0].width();
    let (w_comb, one_hot_expected) = build_selector_linear_weights::<F, EF>(
        cfg,
        width,
        gates,
        sel_vars,
        &aux.mono_query,
        &aux.q_fin_gate,
        &r_gate,
        &rho_full,
        eta,
    )?;
    let mut sel_claim = s_hat_at_rho + eta * one_hot_expected;
    let mut eta_pow = eta * eta;
    for &v in &aux.init_ntt_at_q {
        sel_claim += eta_pow * EF::from_base(v);
        eta_pow *= eta;
    }
    for &v in &aux.init_b0_at_q {
        sel_claim += eta_pow * EF::from_base(v);
        eta_pow *= eta;
    }
    let sel_opening = whir::prove_zk::<F, EF, H, R>(
        &server_comm.params_zk,
        &mut child,
        &server_comm.state,
        &w_comb,
        sel_claim,
        rng,
    )
    .map_err(convert)?;

    Ok(PrivatePlaintextV18Proof {
        v18_proof: super::classical::HypercubeVirtualGkrProof::from_parts(id, payload),
        selector_proof: PrivatePlaintextSelectorProof {
            sel_root: server_comm.comm.root,
            mask_root: mask_comm.root,
            mask_sum,
            bool_sumcheck,
            s_hat_at_rho,
            mask_eval,
            init_ntt_at_q: aux.init_ntt_at_q,
            init_b0_at_q: aux.init_b0_at_q,
            sel_opening,
            mask_opening,
        },
    })
}

/// Convenience consuming wrapper accepting `Vec<PBSTrace<F>>`.
#[allow(clippy::too_many_arguments)]
pub fn prove_v18_private_plaintext_zk_consuming<F, EF, H, R>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &super::classical::ProverSetup<F, MwWhirParams<F, EF>, H>,
    gates: &[PrivatePlaintextGate<F>],
    server_comm: &ServerPlaintextCommitment<F, EF, H>,
    traces: Vec<PBSTrace<F>>,
    rng: &mut R,
    stats: &mut ProverStatistics,
) -> Result<
    PrivatePlaintextV18Proof<
        F,
        EF,
        pcs::matrix_weighted::whir::Proof<F, EF, H::Output>,
        pcs::matrix_weighted::whir::Proof<F, EF, H::Output>,
        pcs::matrix_weighted::whir::MultiRootProof<F, EF, H::Output>,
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
    let mut builder = super::classical::new_v18_streaming_builder(bundle, setup, traces.len())?;
    for tr in traces {
        builder.push_trace(tr)?;
    }
    prove_v18_private_plaintext_zk_from_streamed::<F, EF, H, R>(
        bundle,
        setup,
        gates,
        server_comm,
        builder,
        rng,
        stats,
    )
}

/// Verify a Wave-11 **Server-Private Plaintext-Input ZKP** proof!
/// If `expected_server_root` is `Some(root)`, enforces that the proof used that exact pre-committed
/// server plaintext dataset/model!
#[allow(clippy::too_many_arguments)]
pub fn verify_v18_private_plaintext_zk<F, EF, H>(
    bundle: &ProfileParameters<MwWhirParams<F, EF>>,
    setup: &super::classical::VerifierSetup<H::Output>,
    gates: &[PrivatePlaintextGate<F>],
    expected_server_root: Option<H::Output>,
    proof: &PrivatePlaintextV18Proof<
        F,
        EF,
        pcs::matrix_weighted::whir::Proof<F, EF, H::Output>,
        pcs::matrix_weighted::whir::Proof<F, EF, H::Output>,
        pcs::matrix_weighted::whir::MultiRootProof<F, EF, H::Output>,
        H::Output,
    >,
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    let num_gates = gates.len();
    if num_gates == 0 {
        return Err(error("private plaintext verify empty gates"));
    }
    let p = gates[0].candidate_initials.len();
    if p < 2 {
        return Err(error("private plaintext modulus must be >= 2"));
    }
    if let Some(exp) = expected_server_root {
        if proof.selector_proof.sel_root != exp {
            return Err(error("server plaintext commitment root mismatch"));
        }
    }
    let cfg = &setup.inner_ref().config;
    for gate in gates {
        if gate.candidate_initials.len() != p
            || gate.input_a.len() != cfg.lwe
            || gate.output_a.len() != cfg.lwe
            || gate
                .candidate_initials
                .iter()
                .any(|init| init.len() != 2 * cfg.n || init[..cfg.n].iter().any(|v| !v.is_zero()))
        {
            return Err(error("private plaintext verify gate shape mismatch"));
        }
    }
    bundle
        .profile()
        .validate_field::<F, EF>()
        .map_err(convert)?;
    let id = bundle.profile().id();
    if id != setup.profile_id()
        || id != proof.v18_proof.profile_id
        || setup.hash_suite() != H::SUITE_ID
    {
        return Err(error("private plaintext verifier profile or hash suite mismatch"));
    }

    let sel = &proof.selector_proof;
    let mut transcript = bundle.profile().parent_transcript::<F>().map_err(convert)?;
    transcript.append_message(b"HasteBoots merkle hash suite v1", &H::SUITE_ID);
    transcript.append_message(
        b"HasteBoots v18 private plaintext ZKP header v1",
        &(num_gates as u64, p as u64, sel.sel_root, gates),
    );

    let public_input_as: Vec<&[F]> = gates.iter().map(|g| g.input_a.as_slice()).collect();
    let public_outputs: Vec<(&[F], F)> = gates
        .iter()
        .map(|g| (g.output_a.as_slice(), g.output_b))
        .collect();

    let (mono_query, q_fin_gate, mut parent_trans) = verify_hypercube_v18_private_init::<
        F,
        EF,
        H,
        MwWhirParams<F, EF>,
    >(
        &super::classical::parameters(bundle),
        setup.inner_ref(),
        &public_input_as,
        &public_outputs,
        &sel.init_ntt_at_q,
        &sel.init_b0_at_q,
        &proof.v18_proof.payload,
        Some(transcript),
    )?;

    let mut child_seed = [0u8; 32];
    parent_trans.get_challenge_bytes(
        b"HasteBoots v18 private plaintext sel seed v1",
        &mut child_seed,
    );
    let mut child: Transcript<EF> = Transcript::new_direct_extension::<F>();
    child.append_message(
        b"HasteBoots v18 private plaintext init evals v1",
        &(child_seed, &sel.init_ntt_at_q, &sel.init_b0_at_q),
    );

    let sel_vars = selector_logical_vars(num_gates, p);
    let n_vars = sel_vars + 1;
    let g_bits = num_gates.next_power_of_two().ilog2() as usize;
    if sel.bool_sumcheck.len() != n_vars {
        return Err(error("private plaintext sumcheck round count mismatch"));
    }

    let r_bool: Vec<EF> = (0..sel_vars)
        .map(|_| child.get_challenge(b"HasteBoots private plaintext r_bool"))
        .collect();
    let r_gate: Vec<EF> = (0..g_bits)
        .map(|_| child.get_challenge(b"HasteBoots private plaintext r_gate"))
        .collect();

    let m_vars = mask_logical_vars_deg3(n_vars, EF::D);
    child.append_message(
        b"HasteBoots private plaintext mask commit v1",
        &(sel.mask_root, sel.mask_sum, m_vars as u64),
    );
    let alpha: EF = child.get_challenge(b"HasteBoots private plaintext mask alpha");

    let mut sum_masked = alpha * sel.mask_sum;
    let mut rho_full = Vec::with_capacity(n_vars);
    for (step, &poly) in sel.bool_sumcheck.iter().enumerate() {
        child.append_message(
            b"HasteBoots private plaintext sumcheck v1",
            &(step as u64, poly),
        );
        let r_step: EF = child.get_challenge(b"HasteBoots private plaintext rho");
        let mc1 = sum_masked - poly[0] - poly[0] - poly[1] - poly[2];
        sum_masked = poly[0] + r_step * (mc1 + r_step * (poly[1] + r_step * poly[2]));
        rho_full.push(r_step);
    }

    let mut w_bool_at_rho = EF::one() - rho_full[sel_vars];
    for i in 0..sel_vars {
        let r = r_bool[i];
        let x = rho_full[i];
        w_bool_at_rho *= r * x + (EF::one() - r) * (EF::one() - x);
    }
    if w_bool_at_rho * sel.s_hat_at_rho * (EF::one() - sel.s_hat_at_rho) + alpha * sel.mask_eval
        != sum_masked
    {
        return Err(error("private plaintext Booleanity sumcheck verification failed"));
    }

    child.append_message(
        b"HasteBoots private plaintext terminals v1",
        &(sel.s_hat_at_rho, sel.mask_eval),
    );
    let mask_gamma: EF = child.get_challenge(b"HasteBoots private plaintext mask gamma");
    let w_mask = mask_weights_deg3::<F, EF>(&rho_full, mask_gamma, m_vars);
    let mask_claim = sel.mask_eval + mask_gamma * sel.mask_sum;
    let mask_params_zk = selector_zk_params(&bundle.roles()[2], m_vars)?;
    whir::verify_zk::<F, EF, H, _>(
        &mask_params_zk,
        &mut child,
        &WhirCommitment {
            root: sel.mask_root,
        },
        m_vars,
        mask_claim,
        &sel.mask_opening,
        |z| Ok(eval_mle_at_ext(&w_mask, z)),
    )
    .map_err(convert)?;

    let eta: EF = child.get_challenge(b"HasteBoots private plaintext sel eta");
    let width = bundle.roles()[0].width();
    let (w_comb, one_hot_expected) = build_selector_linear_weights::<F, EF>(
        cfg,
        width,
        gates,
        sel_vars,
        &mono_query,
        &q_fin_gate,
        &r_gate,
        &rho_full,
        eta,
    )?;
    let mut sel_claim = sel.s_hat_at_rho + eta * one_hot_expected;
    let mut eta_pow = eta * eta;
    for &v in &sel.init_ntt_at_q {
        sel_claim += eta_pow * EF::from_base(v);
        eta_pow *= eta;
    }
    for &v in &sel.init_b0_at_q {
        sel_claim += eta_pow * EF::from_base(v);
        eta_pow *= eta;
    }
    let sel_params_zk = selector_zk_params(&bundle.roles()[2], n_vars)?;
    whir::verify_zk::<F, EF, H, _>(
        &sel_params_zk,
        &mut child,
        &WhirCommitment { root: sel.sel_root },
        n_vars,
        sel_claim,
        &sel.sel_opening,
        |z| Ok(eval_mle_at_ext(&w_comb, z)),
    )
    .map_err(convert)?;

    Ok(())
}
