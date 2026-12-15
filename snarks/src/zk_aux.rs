//! Batched Auxiliary ZK-WHIR Oracle & Full-Transcript HVZK (`z_IP = 0`) Engine for `Protocol-14`.
//!
//! Replaces all 8 separate auxiliary ZK-WHIR openings (`4` `PackedZeroMask`s, `2` `ZkLayerMask`s,
//! and `2` committed-RHS multiplicity vectors) PLUS blinds all 19 cleartext evaluation fields
//! via a single upfront uniform `aux_mask` commitment (`m_pad = 15..16`), a 3-gate-blinded
//! scalar ZeroCheck (`A(x)B(x) - (tilde_C(x) - R_C(x)) = 0`) with an exact triangular HVZK
//! simulator bijection, and ONE single 4-root `whir::prove_shared_multi_root_zk` proof
//! (`[aux_mask, tilde_br_mult, tilde_ks_mult, tilde_gate_c]`) with disjoint-slot uniform cross-evals.

use crate::packed_extension_lookup::canonical::gkr::{CubicPoly, zk::ZkLayerMask};
use algebra::{AbstractExtensionField, Field, NTTField};
use helper::{FiatShamirTranscript, Transcript};
use pcs::{
    matrix_weighted::backend::BlindedLinearCheck,
    utils::hash::Hash,
    whir::{self, Commitment, Parameters as WhirParams, SharedMultiRootProof, State as WhirState},
};
use rand::{CryptoRng, Rng};
use serde::{Deserialize, Serialize};
use sumcheck::{
    packed::PackedShape,
    packed_zero::zk_mask::{self, MaskTranscriptChallenges, PackedZeroMask},
};

/// Error produced by the batched auxiliary HVZK engine.
#[derive(Debug, thiserror::Error)]
#[error("zk_aux: {0}")]
pub struct Error(pub String);

fn err(msg: impl Into<String>) -> Error {
    Error(msg.into())
}

// gamma_lin starts at power one. The separate anchor has degree zero.
// Extracted by check-hasteboots-lift-budget for WhirPlanBudget.preflight.
fn aux_equations_fit(equations: u64) -> bool {
    equations <= 281_474_976_710_656 // 2^48
}

enum AuxCursorError {
    Overflow,
    Capacity(usize),
}

// Return the old offset and advance only after both checks pass.
// Extracted by check-hasteboots-lift-budget for both allocation paths.
fn reserve_aux(cursor: &mut usize, len: usize, limit: usize) -> Result<usize, AuxCursorError> {
    let off = *cursor;
    let Some(end) = off.checked_add(len) else {
        return Err(AuxCursorError::Overflow);
    };
    if end > limit {
        return Err(AuxCursorError::Capacity(end));
    }
    *cursor = end;
    Ok(off)
}

fn borrow_aux<'a, F>(
    xs: &'a [F],
    cursor: &mut usize,
    len: usize,
    limit: usize,
) -> Result<(usize, &'a [F]), AuxCursorError> {
    match reserve_aux(cursor, len, limit) {
        Ok(off) => Ok((off, &xs[off..*cursor])),
        Err(e) => Err(e),
    }
}

fn own_aux<F: Copy>(
    xs: &[F],
    cursor: &mut usize,
    len: usize,
    limit: usize,
) -> Result<(usize, Vec<F>), AuxCursorError> {
    match borrow_aux(xs, cursor, len, limit) {
        Ok((off, slice)) => Ok((off, slice.to_vec())),
        Err(e) => Err(e),
    }
}

fn aux_alloc_error(e: AuxCursorError, limit: usize, m_pad: usize) -> Error {
    match e {
        AuxCursorError::Overflow => err("aux_mask cursor overflow"),
        AuxCursorError::Capacity(end) => err(format!(
            "aux_mask capacity exceeded: need {end} > usable_limit {limit} (m_pad={m_pad})"
        )),
    }
}

#[test]
fn owned_aux_preserves_interval_and_cursor() {
    let mut xs = [7, 11, 13, 17, 19];
    let mut cursor = 1;
    let Ok((off, words)) = own_aux(&xs, &mut cursor, 3, 4) else {
        panic!("valid interval rejected");
    };
    xs.fill(0);
    assert_eq!((off, cursor), (1, 4));
    assert_eq!(words, [11, 13, 17]);
    assert!(matches!(own_aux(&xs, &mut cursor, 0, 4), Ok((4, v)) if v.is_empty()));
    assert!(matches!(
        own_aux(&xs, &mut cursor, 1, 4),
        Err(AuxCursorError::Capacity(5))
    ));
    assert!(matches!(
        own_aux(&xs, &mut cursor, usize::MAX, 4),
        Err(AuxCursorError::Overflow)
    ));
    assert_eq!(cursor, 4);
}

#[test]
fn aux_cursor_boundaries() {
    let mut cursor = 32260;
    assert!(matches!(reserve_aux(&mut cursor, 4, 32264), Ok(32260)));
    assert!(matches!(reserve_aux(&mut cursor, 0, 32264), Ok(32264)));
    assert!(matches!(
        reserve_aux(&mut cursor, 1, 32264),
        Err(AuxCursorError::Capacity(32265))
    ));
    assert_eq!(cursor, 32264);
    assert!(matches!(
        reserve_aux(&mut cursor, usize::MAX, usize::MAX),
        Err(AuxCursorError::Overflow)
    ));
    assert_eq!(cursor, 32264);
    assert!(matches!(
        reserve_aux(&mut cursor, usize::MAX - 32264, usize::MAX),
        Ok(32264)
    ));
    assert_eq!(cursor, usize::MAX);
}

#[test]
fn aux_equation_degree_limit() {
    assert!(aux_equations_fit(0));
    assert!(aux_equations_fit(1 << 48));
    assert!(!aux_equations_fit((1 << 48) + 1));
    assert!(!aux_equations_fit(u64::MAX));
}

/// Public base-field OTP slot representing a blinded vector `v[i] = masked[i] - aux_mask[offset + i]`.
#[derive(Clone, Debug)]
pub struct BaseOtpSlot<F> {
    /// Starting base-field index in `aux_mask`.
    pub offset: usize,
    /// Blinded vector `v + r` sent on the wire.
    pub masked: Vec<F>,
}

/// Public extension-field OTP slot representing `v = masked - sum_d monomial(d) * aux_mask[offset + d]`.
#[derive(Clone, Copy, Debug)]
pub struct ExtOtpSlot<EF> {
    /// Starting base-field index in `aux_mask` (`EF::D` consecutive base elements).
    pub offset: usize,
    /// Blinded value `v + r` sent on the wire.
    pub masked: EF,
}

/// Output wire of a degree-2 multiplication gate `c = a * b`, committed as
/// `tilde_c = c + r_C` at `gate_c[gate_idx * D .. (gate_idx + 1) * D]` with `r_C` at `aux_mask[r_offset..]`.
#[derive(Clone, Copy, Debug)]
pub struct GateOutSlot {
    /// Index of this gate (`0..num_real_gates`).
    pub gate_idx: usize,
    /// Base-field offset of `r_C` in `aux_mask` (`EF::D` consecutive base elements).
    pub r_offset: usize,
}

/// Sparse affine expression over `aux_mask` and `gate_c` base-field slots:
/// `val = constant + sum_{(i, c)} c * aux_mask[i] + sum_{(j, d)} d * gate_c[j]`.
#[derive(Clone, Debug, Default)]
pub struct AuxExpr<EF: Field> {
    pub constant: EF,
    pub aux_terms: Vec<(usize, EF)>,
    pub gate_terms: Vec<(usize, EF)>,
}

impl<EF: Field> AuxExpr<EF> {
    /// Zero expression.
    pub fn zero() -> Self {
        Self {
            constant: EF::zero(),
            aux_terms: Vec::new(),
            gate_terms: Vec::new(),
        }
    }

    /// Constant expression.
    pub fn constant(c: EF) -> Self {
        Self {
            constant: c,
            aux_terms: Vec::new(),
            gate_terms: Vec::new(),
        }
    }

    /// Add `scale * (masked - aux_mask[offset])` for a single base-field OTP slot entry.
    pub fn add_unmasked_base<F: Field>(&mut self, scale: EF, masked_val: F, aux_offset: usize)
    where
        EF: AbstractExtensionField<F>,
    {
        if scale.is_zero() {
            return;
        }
        self.constant += scale * masked_val;
        self.aux_terms.push((aux_offset, -scale));
    }

    /// Add `scale * (masked - r_ext)` for an extension-field OTP slot (`EF::D` base elements).
    pub fn add_unmasked_ext<F: Field>(&mut self, scale: EF, slot: ExtOtpSlot<EF>)
    where
        EF: AbstractExtensionField<F>,
    {
        if scale.is_zero() {
            return;
        }
        self.constant += scale * slot.masked;
        for d in 0..EF::D {
            self.aux_terms
                .push((slot.offset + d, -(scale * EF::monomial(d))));
        }
    }

    /// Add `scale * aux_mask[offset]` directly (e.g., for sumcheck mask coefficients or raw OTPs).
    pub fn add_raw_aux(&mut self, scale: EF, aux_offset: usize) {
        if !scale.is_zero() {
            self.aux_terms.push((aux_offset, scale));
        }
    }

    /// Add `scale * sum_d monomial(d) * aux_mask[offset + d]` directly.
    pub fn add_raw_aux_ext<F: Field>(&mut self, scale: EF, aux_offset: usize)
    where
        EF: AbstractExtensionField<F>,
    {
        if scale.is_zero() {
            return;
        }
        for d in 0..EF::D {
            self.aux_terms.push((aux_offset + d, scale * EF::monomial(d)));
        }
    }

    /// Add `scale * c = scale * (tilde_c - r_C)` for a degree-2 gate output wire.
    pub fn add_gate_out<F: Field>(&mut self, scale: EF, gate: GateOutSlot)
    where
        EF: AbstractExtensionField<F>,
    {
        if scale.is_zero() {
            return;
        }
        let g_base = gate.gate_idx * EF::D;
        for d in 0..EF::D {
            let coeff = scale * EF::monomial(d);
            self.gate_terms.push((g_base + d, coeff));
            self.aux_terms.push((gate.r_offset + d, -coeff));
        }
    }

    /// Add a scaled copy of another `AuxExpr`.
    pub fn add_scaled(&mut self, scale: EF, other: &AuxExpr<EF>) {
        if scale.is_zero() {
            return;
        }
        self.constant += scale * other.constant;
        for &(idx, c) in &other.aux_terms {
            self.aux_terms.push((idx, scale * c));
        }
        for &(idx, c) in &other.gate_terms {
            self.gate_terms.push((idx, scale * c));
        }
    }

    /// Evaluate `self` against concrete `aux_evals` and `gate_evals` slices.
    pub fn eval<F: Field>(&self, aux_evals: &[F], gate_evals: &[F]) -> EF
    where
        EF: AbstractExtensionField<F>,
    {
        let acc = eval_terms(aux_evals, &self.aux_terms, self.constant);
        eval_terms(gate_evals, &self.gate_terms, acc)
    }
}

/// Complete batched auxiliary HVZK proof serialized once at the end of `Protocol-14`:
/// authenticates all 6 sumcheck masks, both committed-RHS multiplicities, all 19 blinded
/// evaluation fields' linear identities, and all ~1,600 degree-2 terminal gates via ONE
/// single 4-root `SharedMultiRootProof`!
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AuxBatchProof<F: Field, EF: Field, O> {
    /// Upfront uniform `aux_mask` WHIR commitment root (committed before Stage 1).
    pub aux_mask_root: O,
    /// `tilde_gate_c = gate_c + r_C` WHIR commitment root (committed after Role-2).
    pub gate_c_root: O,
    /// Claimed linear combination `<gate_c, lin_gate_w>` (100% uniform via `r_C`).
    pub y_lin_gate: EF,
    /// `gate_vars`-round HyperPlonk-masked scalar ZeroCheck polynomials for `A*B - (tilde_C - R_C) = 0`.
    pub gate_sumcheck: Vec<CubicPoly<EF>>,
    /// Terminal ZeroCheck evaluations `(A(z), B(z), tilde_C(z), R_C(z))`
    /// (100% jointly uniform in `EF^4` with `y_lin_gate` via the 4-gate triangular bijection!).
    pub gate_terminal: [EF; 4],
    /// Uniform cross-evaluations `c_{u, s}` for `u != s` across the 4 roots (`12` `EF` elements),
    /// each independently blinded by its dedicated uniform slot `B_s`.
    pub cross_evals: Vec<EF>,
    /// ONE single 4-root ZK-WHIR proof opening `[aux_mask, tilde_br_mult, tilde_ks_mult, tilde_gate_c]`.
    pub shared_proof: SharedMultiRootProof<F, EF, O>,
}

/// Compute the deterministic padded variable count `m_pad` for the 4-root batched Aux ZK-WHIR
/// oracle (`k_0 = 2, k_next = 3, fv = 6`), guaranteeing Shamir hiding margin
/// `>= initial_queries * 4 + 64` beyond `max_active_slots + 4 * ext_deg`.
pub fn compute_aux_pad_vars(
    max_active_slots: usize,
    initial_queries: usize,
    ext_deg: usize,
) -> usize {
    let min_len = max_active_slots + 4 * ext_deg + initial_queries * 4 + 64;
    (min_len.next_power_of_two().ilog2() as usize).max(10)
}

/// Build the uniform WHIR parameters for all 4 batched auxiliary ZK-WHIR polynomials.
pub fn aux_whir_params<F, EF>(
    m_pad: usize,
    blowup: usize,
    initial_queries: usize,
    pow_bits: usize,
) -> Result<WhirParams<F, EF>, Error>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
{
    let mut p = WhirParams::<F, EF>::with_first_folding(
        m_pad,
        blowup,
        initial_queries,
        2,
        3,
        6,
    )
    .map_err(|e| err(e.to_string()))?;
    if pow_bits > 0 {
        p = p.with_pow_bits(pow_bits).map_err(|e| err(e.to_string()))?;
    }
    Ok(p)
}

#[inline]
fn shamir_tail_len(initial_queries: usize) -> usize {
    initial_queries * 4 + 64
}

/// Cross-eval blinding slot offset `B_stage` (`stage ∈ {0,1,2,3}`), placed STRICTLY BELOW
/// the top `shamir_min` uniform random entries `[full_len - shamir_min .. full_len)` so that
/// lower-triangular `evals_to_monomial_coeffs` preserves i.i.d. uniform top-`shamir_min`
/// monomial coefficients (full Vandermonde-MDS Shamir `q`-query hiding on ALL blocks including Block 0!).
#[inline]
fn blind_slot_offset(full_len: usize, shamir_min: usize, ext_deg: usize, stage: usize) -> usize {
    full_len - shamir_min - (4 - stage) * ext_deg
}

// Append the claim pad weights in the same basis order on both sides.
fn extend_mult_weights<F: Field, T: AbstractExtensionField<F>>(
    mut weights: Vec<T>,
    zero: T,
    one: F,
) -> Vec<T> {
    let mut d = 0;
    while d < T::D {
        weights.push(zero.with_base_component(d, one));
        d += 1;
    }
    weights
}

#[test]
fn claim_weights_append_one_basis_in_order() {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    use num_traits::{One, Zero};

    for n in [0, 1, 7, 32260] {
        let weights = vec![-E::one(); n];
        let out = extend_mult_weights(weights.clone(), E::zero(), F::one());
        assert_eq!(&out[..n], &weights);
        assert_eq!(out.len(), n + 4);
        for d in 0..4 {
            assert_eq!(out[n + d], E::monomial(d));
            for (j, &x) in out[n + d].as_base_slice().iter().enumerate() {
                assert_eq!(x, if d == j { F::one() } else { F::zero() });
            }
        }
    }
}

// The last extension-degree words are a separate pad for the weighted claim.
fn masked_mult_words<F: Field + core::ops::Add<Output = F>>(
    mult: &[F],
    masks: &[F],
    full_len: usize,
) -> Vec<F> {
    let mut words = Vec::with_capacity(full_len);
    let mut i = 0;
    while i < masks.len() {
        let r = masks[i];
        let value = if i < mult.len() { mult[i] + r } else { r };
        words.push(value.canonicalized());
        i += 1;
    }
    words
}

#[test]
fn masked_mult_preserves_the_extra_pad_and_canonicalizes() {
    use algebra::Goldilocks as F;
    use num_traits::One;

    for n in [0, 1, 17, 32260] {
        let mult = vec![-F::one(); n];
        let masks: Vec<_> = (0..n + 4).map(|i| F::from(i + 1)).collect();
        let words = masked_mult_words(&mult, &masks, 32768);
        assert_eq!(words.len(), n + 4);
        assert!(words.iter().all(|x| x.is_canonical()));
        assert_eq!(&words[n..], &masks[n..]);
        for (i, &word) in words[..n].iter().enumerate() {
            assert_eq!(word, F::from(i));
        }
    }
}

// Consume a draw even for each cleared coordinate to preserve the RNG stream.
fn complete_aux_table<F: Field, D: FnMut() -> F>(
    mut evals: Vec<F>,
    full_len: usize,
    blind: usize,
    degree: usize,
    draw: &mut D,
) -> Vec<F> {
    while evals.len() < full_len {
        evals.push(draw());
    }
    let mut i = blind;
    let end = blind + degree;
    while i < end {
        evals[i] = F::zero();
        i += 1;
    }
    evals
}

#[test]
fn table_completion_consumes_cleared_draws_and_keeps_the_tail() {
    use algebra::Goldilocks as F;
    use num_traits::Zero;
    use rand::{SeedableRng, rngs::StdRng};

    for stage in 0..4 {
        let mut rng = StdRng::seed_from_u64(209 + stage as u64);
        let prefix: Vec<_> = (0..stage * 4).map(|_| F::random(&mut rng)).collect();
        let mut reference = rng.clone();
        let mut expected = prefix.clone();
        expected.resize_with(64, || F::random(&mut reference));
        let blind = blind_slot_offset(64, 16, 4, stage);
        expected[blind..blind + 4].fill(F::zero());
        let actual = complete_aux_table(prefix, 64, blind, 4, &mut || F::random(&mut rng));
        assert_eq!(actual, expected);
        assert_eq!(F::random(&mut rng), F::random(&mut reference));
    }
}

#[inline]
fn eq_scalar<EF: Field>(a: EF, b: EF) -> EF {
    (EF::one() - a) * (EF::one() - b) + a * b
}

// Visit low bits first. Each old weight splits between its existing
// position and the new upper half, using a single field multiplication.
fn build_eq_table<T>(point: &[T], one: T) -> Vec<T>
where
    T: Copy + core::ops::Sub<Output = T> + core::ops::Mul<Output = T>,
{
    let mut tbl = Vec::with_capacity(1usize << point.len());
    tbl.push(one);
    let mut j = 0;
    while j < point.len() {
        let p = point[j];
        let size = tbl.len();
        let mut i = 0;
        while i < size {
            let v = tbl[i];
            let high = v * p;
            tbl[i] = v - high;
            tbl.push(high);
            i += 1;
        }
        j += 1;
    }
    tbl
}

#[test]
fn equality_table_matches_boolean_weights() {
    use algebra::GoldilocksExtension4 as E;
    use num_traits::{One, Zero};
    use rand::{SeedableRng, rngs::StdRng};

    let mut rng = StdRng::seed_from_u64(1809);
    let mut point = Vec::new();
    for k in 0..=12 {
        let tbl = build_eq_table(&point, E::one());
        assert_eq!(tbl.len(), 1 << k);
        for (j, &weight) in tbl.iter().enumerate() {
            let expected = point.iter().enumerate().fold(E::one(), |v, (i, &x)| {
                v * if j & (1 << i) == 0 { E::one() - x } else { x }
            });
            assert_eq!(weight, expected);
        }
        point.push(E::random(&mut rng));
    }
    for j in 0..64 {
        let point: Vec<_> = (0..6)
            .map(|i| {
                if j & (1 << i) == 0 {
                    E::zero()
                } else {
                    E::one()
                }
            })
            .collect();
        for (i, &weight) in build_eq_table(&point, E::one()).iter().enumerate() {
            assert_eq!(weight, if i == j { E::one() } else { E::zero() });
        }
    }
}

// Accumulate E(X) * (A(X) * B(X) - (TC(X) - RC(X))) at X = 0, 1, 2, 3.
// Adjacent entries are the two endpoints of the current coordinate.
#[inline]
fn gate_samples<T>(eq: &[T], a: &[T], b: &[T], tc: &[T], rc: &[T], zero: T) -> [T; 4]
where
    T: Copy + core::ops::AddAssign + core::ops::Sub<Output = T> + core::ops::Mul<Output = T>,
{
    let half = a.len() / 2;
    let mut evals = [zero; 4];
    let mut j = 0;
    while j < half {
        let lo = 2 * j;
        let hi = lo + 1;
        let mut e_x = eq[lo];
        let mut a_x = a[lo];
        let mut b_x = b[lo];
        let mut c_x = tc[lo] - rc[lo];
        let de = eq[hi] - e_x;
        let da = a[hi] - a_x;
        let db = b[hi] - b_x;
        let dc = (tc[hi] - rc[hi]) - c_x;
        let mut k = 0;
        while k < 4 {
            evals[k] += e_x * (a_x * b_x - c_x);
            e_x += de;
            a_x += da;
            b_x += db;
            c_x += dc;
            k += 1;
        }
        j += 1;
    }
    evals
}

// Fold in ascending order. At index b, all earlier writes are below 2*b.
#[inline]
fn fold_gate_pair<T>(row: &mut [T], b: usize, z: T)
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Sub<Output = T> + core::ops::Mul<Output = T>,
{
    let lo = row[2 * b];
    let hi = row[2 * b + 1];
    row[b] = lo + z * (hi - lo);
}

#[inline]
fn fold_gate_tables<T>(eq: &mut [T], a: &mut [T], b: &mut [T], tc: &mut [T], rc: &mut [T], z: T)
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Sub<Output = T> + core::ops::Mul<Output = T>,
{
    let half = a.len() / 2;
    let mut j = 0;
    while j < half {
        fold_gate_pair(eq, j, z);
        fold_gate_pair(a, j, z);
        fold_gate_pair(b, j, z);
        fold_gate_pair(tc, j, z);
        fold_gate_pair(rc, j, z);
        j += 1;
    }
}

#[inline]
fn gate_prefix<T>(xs: &mut [T]) -> &mut [T] {
    let half = xs.len() / 2;
    &mut xs[..half]
}

// The next round sees only the folded half of each buffer.
#[inline]
fn gate_step<'a, T>(
    eq: &'a mut [T],
    a: &'a mut [T],
    b: &'a mut [T],
    tc: &'a mut [T],
    rc: &'a mut [T],
    z: T,
) -> (
    &'a mut [T],
    &'a mut [T],
    &'a mut [T],
    &'a mut [T],
    &'a mut [T],
)
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Sub<Output = T> + core::ops::Mul<Output = T>,
{
    fold_gate_tables(eq, a, b, tc, rc, z);
    (
        gate_prefix(eq),
        gate_prefix(a),
        gate_prefix(b),
        gate_prefix(tc),
        gate_prefix(rc),
    )
}

#[test]
fn borrowed_masks_share_storage_and_reject_overflow() {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};

    let xs: Vec<_> = (0..32264).map(F::new).collect();
    for layers in [0, 1, 2, 7, 16, 32, 72] {
        let len = layer_mask_len(layers, 4).unwrap();
        assert_eq!(len, (1..=layers).map(|k| (1 + 3 * k) * 4).sum::<usize>());
        let mut cursor = xs.len() - len;
        let Ok((start, slice)) = borrow_aux(&xs, &mut cursor, len, xs.len()) else {
            panic!("valid interval rejected");
        };
        assert_eq!(cursor, xs.len());
        assert!(std::ptr::eq(slice, &xs[start..]));
        let masks = decode_layers::<F, E>(slice, layers);
        assert_eq!(masks.len(), layers);
        let mut pos = start;
        for (j, mask) in masks.iter().enumerate() {
            assert_eq!(mask.terms.len(), j + 1);
            for word in std::iter::once(&mask.c0).chain(mask.terms.iter().flatten()) {
                assert_eq!(word.as_base_slice(), &xs[pos..pos + 4]);
                pos += 4;
            }
        }
        assert_eq!(pos, cursor);
        for len in [1, usize::MAX] {
            assert!(borrow_aux(&xs, &mut cursor, len, xs.len()).is_err());
            assert_eq!(cursor, xs.len());
        }
    }
    assert_eq!(layer_mask_len(usize::MAX, 4), None);
    assert_eq!(layer_mask_len(usize::MAX / 3, 4), None);
    assert_eq!(layer_mask_len(usize::MAX / 4, 4), None);
    assert_eq!(layer_mask_len(1, usize::MAX), None);
}

#[test]
fn mask_decoder_preserves_coordinates_and_cursor() {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};

    let mut pos = 3;
    let xs: Vec<_> = (0..1024)
        .map(|i| F::new(F::MODULUS_VALUE + i))
        .collect();
    for count in [0, 1, 2, 7, 13, 16] {
        let (constant, terms, end) = decode_mask::<F, E>(&xs, pos, count);
        assert_eq!(terms.len(), count);
        assert_eq!(end, pos + 4 * (1 + 3 * count));
        let decoded: Vec<_> = std::iter::once(constant)
            .chain(terms.into_iter().flatten())
            .flat_map(|word| word.as_base_slice().to_vec())
            .collect();
        // Equality modulo the field would miss normalization of lazy representatives.
        let wire = |v: &[F]| bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap();
        assert_eq!(wire(&decoded), wire(&xs[pos..end]));
        pos = end;
    }
}

#[test]
fn gate_samples_and_folds_match_out_of_place_evaluation() {
    use algebra::GoldilocksExtension4 as E;
    use num_traits::{Inv, One, Zero};
    use rand::{SeedableRng, rngs::StdRng};

    let mut rng = StdRng::seed_from_u64(713);
    let mut rows: [Vec<E>; 5] =
        std::array::from_fn(|_| (0..4096).map(|_| E::random(&mut rng)).collect());
    let mut round = 0;
    while rows[0].len() > 1 {
        let z = match round {
            0 => E::zero(),
            1 => E::one(),
            _ => E::random(&mut rng),
        };
        let before = rows.clone();
        let [eq, a, b, tc, rc] = &mut rows;
        let samples = gate_samples(eq, a, b, tc, rc, E::zero());
        let one = E::one();
        let two = one + one;
        let three = two + one;
        let rho = E::random(&mut rng);
        let mask = (three, two, one, two + three);
        let (c0, c1, c2, c3) = gate_cubic(samples, (three + three).inv(), rho, mask);
        for (x, actual) in [E::zero(), one, two, two + one].into_iter().zip(samples) {
            let expected = (0..a.len() / 2).fold(E::zero(), |sum, j| {
                let at = |v: &[E]| (one - x) * v[2 * j] + x * v[2 * j + 1];
                sum + at(eq) * (at(a) * at(b) - (at(tc) - at(rc)))
            });
            assert_eq!(actual, expected);
            let masked = mask.0 + x * (mask.1 + x * (mask.2 + x * mask.3));
            assert_eq!(c0 + x * (c1 + x * (c2 + x * c3)), expected + rho * masked);
        }
        let (e, l, r, c, p) = gate_step(eq, a, b, tc, rc, z);
        for (live, old) in [e, l, r, c, p].into_iter().zip(&before) {
            assert_eq!(live.len(), old.len() / 2);
            for (&out, pair) in live.iter().zip(old.chunks_exact(2)) {
                assert_eq!(out, (E::one() - z) * pair[0] + z * pair[1]);
            }
        }
        for (row, old) in rows.iter_mut().zip(before) {
            let half = old.len() / 2;
            assert_eq!(row[half..], old[half..]);
            row.truncate(half);
        }
        round += 1;
    }
    assert_eq!(round, 12);
}

struct RecordedGate<EF: Field> {
    a: AuxExpr<EF>,
    b: AuxExpr<EF>,
    r_c_offset: usize,
}

#[inline(always)]
fn eval_terms<F, T>(xs: &[F], terms: &[(usize, T)], mut acc: T) -> T
where
    F: Copy,
    T: Copy + core::ops::AddAssign + core::ops::Mul<F, Output = T>,
{
    let mut i = 0;
    while i < terms.len() {
        let (index, coeff) = terms[i];
        acc += coeff * xs[index];
        i += 1;
    }
    acc
}

#[inline(always)]
fn gate_values<F: Field, T: AbstractExtensionField<F>>(
    xs: &[F],
    gates: &[RecordedGate<T>],
    j: usize,
    zero: T,
) -> (T, T, T, T)
where
    T: core::ops::AddAssign
        + core::ops::Mul<F, Output = T>
        + core::ops::Mul<Output = T>
        + core::ops::Add<Output = T>,
{
    if j >= gates.len() {
        return (zero, zero, zero, zero);
    }
    let gate = &gates[j];
    let a = eval_terms(xs, &gate.a.aux_terms, gate.a.constant);
    let b = eval_terms(xs, &gate.b.aux_terms, gate.b.constant);
    let (pad, _) = mask_word::<F, T>(xs, gate.r_c_offset);
    (a, b, a * b + pad, pad)
}

fn gate_columns<F: Field, T: AbstractExtensionField<F>>(
    xs: &[F],
    gates: &[RecordedGate<T>],
    width: usize,
    zero: T,
) -> (Vec<T>, Vec<T>, Vec<T>, Vec<T>)
where
    T: core::ops::AddAssign
        + core::ops::Mul<F, Output = T>
        + core::ops::Mul<Output = T>
        + core::ops::Add<Output = T>,
{
    let mut left = Vec::with_capacity(width);
    let mut right = Vec::with_capacity(width);
    let mut masked = Vec::with_capacity(width);
    let mut pads = Vec::with_capacity(width);
    let mut j = 0;
    while j < width {
        let (a, b, tc, rc) = gate_values(xs, gates, j, zero);
        left.push(a);
        right.push(b);
        masked.push(tc);
        pads.push(rc);
        j += 1;
    }
    (left, right, masked, pads)
}

fn gate_words<F: Field, T: AbstractExtensionField<F>>(rows: &[T], full_len: usize) -> Vec<F> {
    let mut words = Vec::with_capacity(full_len);
    let end = rows.len() * T::D;
    let mut j = 0;
    while j < end {
        let coord = rows[j / T::D].as_base_slice()[j % T::D];
        words.push(coord.canonicalized());
        j += 1;
    }
    words
}

// Only live products need canonicalization. Fill the padded suffix in bulk.
fn padded_gate_words<F: Field, T: AbstractExtensionField<F>>(
    rows: &[T],
    used: usize,
    full_len: usize,
) -> Vec<F> {
    let mut words = gate_words::<F, T>(&rows[..used], full_len);
    words.resize(rows.len() * T::D, F::zero());
    words
}

#[test]
fn gate_columns_match_sparse_inputs_and_zero_padding() {
    use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
    use num_traits::Zero;
    use rand::{SeedableRng, rngs::StdRng};

    let mut rng = StdRng::seed_from_u64(901);
    let xs: Vec<_> = (0..64).map(|_| F::random(&mut rng)).collect();
    let gates: Vec<_> = (0..13)
        .map(|i| RecordedGate {
            a: AuxExpr {
                constant: E::random(&mut rng),
                aux_terms: [0, i, 63, i].map(|j| (j, E::random(&mut rng))).to_vec(),
                gate_terms: Vec::new(),
            },
            b: AuxExpr::constant(E::random(&mut rng)),
            r_c_offset: 12 + 4 * i,
        })
        .collect();
    for n in [0, 1, 8, 13] {
        let width = 16;
        let (a, b, tc, rc) = gate_columns(&xs, &gates[..n], width, E::zero());
        let words = padded_gate_words::<F, E>(&tc, n, 128);
        assert_eq!(words.len(), 4 * width);
        assert!(words.iter().all(|x| x.is_canonical()));
        for (row, group) in tc.iter().zip(words.chunks_exact(4)) {
            assert_eq!(row.as_base_slice(), group);
        }
        for row in [&a, &b, &tc, &rc] {
            assert_eq!(row.len(), width);
            assert!(row[n..].iter().all(Zero::is_zero));
        }
        for (j, g) in gates[..n].iter().enumerate() {
            let left =
                g.a.aux_terms
                    .iter()
                    .fold(g.a.constant, |s, &(i, c)| s + c * xs[i]);
            let pad = E::from_base_fn(|i| xs[g.r_c_offset + i]);
            assert_eq!(
                (a[j], b[j], tc[j], rc[j]),
                (left, g.b.constant, left * g.b.constant + pad, pad)
            );
        }
    }
}

struct MultRegistration<F, EF: Field, H: Hash + Send + Sync> {
    state: Option<WhirState<F, H>>,
    root: H::Output,
    expected_len: usize,
    weights: Vec<EF>,
    tilde_claim: EF,
}

/// Prover-side batched auxiliary HVZK session for `Protocol-14`.
pub struct AuxZkProver<F: Field, EF: Field, H: Hash + Send + Sync> {
    params: WhirParams<F, EF>,
    m_pad: usize,
    full_len: usize,
    shamir_min: usize,
    usable_limit: usize,
    cursor: usize,
    aux_state: WhirState<F, H>,
    aux_root: H::Output,
    linear_eqs: Vec<AuxExpr<EF>>,
    gates: Vec<RecordedGate<EF>>,
    br_mult: Option<MultRegistration<F, EF, H>>,
    ks_mult: Option<MultRegistration<F, EF, H>>,
}

impl<F, EF, H> AuxZkProver<F, EF, H>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    /// Commit a fresh uniform `aux_mask` polynomial of length `2^{m_pad}` BEFORE Stage 1,
    /// setting cross-eval blinding slot `B_0 = 0` and `B_1, B_2, B_3` to uniform random `EF`.
    pub fn new<R: Rng + CryptoRng>(
        m_pad: usize,
        blowup: usize,
        initial_queries: usize,
        pow_bits: usize,
        rng: &mut R,
    ) -> Result<Self, Error> {
        let params = aux_whir_params::<F, EF>(m_pad, blowup, initial_queries, pow_bits)?;
        let full_len = 1usize << m_pad;
        let shamir_min = shamir_tail_len(initial_queries);
        if full_len <= shamir_min + 4 * EF::D {
            return Err(err("aux m_pad too small for Shamir hiding tail"));
        }
        let b0 = blind_slot_offset(full_len, shamir_min, EF::D, 0);
        let usable_limit = b0;
        // Clear B_0 and keep all other slots and the Shamir tail random.
        let evals = complete_aux_table(
            Vec::with_capacity(full_len),
            full_len,
            b0,
            EF::D,
            &mut || F::random(rng),
        );
        let (comm, state) =
            whir::commit::<F, EF, H>(&params, evals).map_err(|e| err(e.to_string()))?;
        Ok(Self {
            params,
            m_pad,
            full_len,
            shamir_min,
            usable_limit,
            cursor: 0,
            aux_state: state,
            aux_root: comm.root,
            linear_eqs: Vec::new(),
            gates: Vec::new(),
            br_mult: None,
            ks_mult: None,
        })
    }

    /// Upfront commitment root of `aux_mask` (must be absorbed into the transcript before Stage 1).
    pub fn aux_mask_root(&self) -> H::Output {
        self.aux_root
    }

    /// Padded variable count `m_pad`.
    pub fn m_pad(&self) -> usize {
        self.m_pad
    }

    /// Underlying WHIR parameters shared by all 4 auxiliary roots.
    pub fn params(&self) -> &WhirParams<F, EF> {
        &self.params
    }

    // Borrow the committed interval when the caller consumes it immediately.
    fn alloc_slice(&mut self, len: usize) -> Result<(usize, &[F]), Error> {
        let limit = self.usable_limit;
        let m_pad = self.m_pad;
        borrow_aux(&self.aux_state.evals, &mut self.cursor, len, limit)
            .map_err(|e| aux_alloc_error(e, limit, m_pad))
    }

    /// Allocate `len` consecutive uniform base-field elements from `aux_mask`.
    pub fn alloc_base(&mut self, len: usize) -> Result<(usize, Vec<F>), Error> {
        own_aux(&self.aux_state.evals, &mut self.cursor, len, self.usable_limit)
            .map_err(|e| aux_alloc_error(e, self.usable_limit, self.m_pad))
    }

    /// Allocate one uniform extension-field element (`EF::D` base elements) from `aux_mask`.
    pub fn alloc_ext(&mut self) -> Result<(usize, EF), Error> {
        let (off, slice) = self.alloc_slice(EF::D)?;
        Ok((off, EF::from_base_slice(slice)))
    }

    /// Blind a base-field vector `values` with fresh OTPs from `aux_mask`, returning `BaseOtpSlot`.
    pub fn blind_base_vec(&mut self, values: &[F]) -> Result<BaseOtpSlot<F>, Error> {
        let (offset, otps) = self.alloc_slice(values.len())?;
        let masked: Vec<F> = values
            .iter()
            .zip(otps)
            .map(|(&v, &r)| (v + r).canonicalized())
            .collect();
        Ok(BaseOtpSlot { offset, masked })
    }

    /// Blind an extension-field element `value` with a fresh OTP from `aux_mask`.
    pub fn blind_ext(&mut self, value: EF) -> Result<ExtOtpSlot<EF>, Error> {
        let (offset, r) = self.alloc_ext()?;
        Ok(ExtOtpSlot {
            offset,
            masked: value + r,
        })
    }

    /// Slice a pre-committed `PackedZeroMask<F>` directly from `aux_mask`.
    pub fn alloc_packed_zero_mask(
        &mut self,
        shape: &PackedShape<F>,
    ) -> Result<(usize, PackedZeroMask<F>), Error> {
        let (_, _, total, _) = zk_mask::mask_geometry(shape).map_err(|e| err(e.to_string()))?;
        let (off, slice) = self.alloc_slice(total)?;
        let mask =
            PackedZeroMask::from_base_slice(shape, slice).map_err(|e| err(e.to_string()))?;
        Ok((off, mask))
    }

    /// Slice `num_layers` pre-committed `ZkLayerMask<EF>`s (`layers 1..=num_layers`) from `aux_mask`.
    pub fn alloc_gkr_layer_masks(
        &mut self,
        num_layers: usize,
    ) -> Result<(usize, Vec<ZkLayerMask<EF>>), Error> {
        let len = layer_mask_len(num_layers, EF::D).ok_or_else(|| err("GKR mask size overflow"))?;
        let (off, slice) = self.alloc_slice(len)?;
        Ok((off, decode_layers::<F, EF>(slice, num_layers)))
    }

    /// Record a linear identity `expr == 0`.
    pub fn add_zero_eq(&mut self, expr: AuxExpr<EF>) {
        self.linear_eqs.push(expr);
    }

    /// Record a `BlindedLinearCheck` emitted by a blinded deferred PCS opening:
    /// `sum_{(idx, coeff)} coeff * aux_mask[idx] == rhs`.
    pub fn add_blinded_linear_check(&mut self, chk: BlindedLinearCheck<F>) -> Result<(), Error> {
        if chk.rhs.len() != EF::D {
            return Err(err("BlindedLinearCheck rhs dimension mismatch"));
        }
        let mut expr = AuxExpr::constant(-EF::from_base_slice(&chk.rhs));
        for (idx, coeff_base) in chk.terms {
            if coeff_base.len() != EF::D {
                return Err(err("BlindedLinearCheck term dimension mismatch"));
            }
            expr.add_raw_aux(EF::from_base_slice(&coeff_base), idx);
        }
        self.linear_eqs.push(expr);
        Ok(())
    }

    /// Record a degree-2 multiplication gate `c = a * b` (where `a, b` depend only on `aux_mask`
    /// and public constants), returning its `GateOutSlot`.
    pub fn add_mul_gate(&mut self, a: AuxExpr<EF>, b: AuxExpr<EF>) -> Result<GateOutSlot, Error> {
        if !a.gate_terms.is_empty() || !b.gate_terms.is_empty() {
            return Err(err("mul gate inputs must not reference gate outputs"));
        }
        let gate_idx = self.gates.len();
        let (r_c_offset, _) = self.alloc_slice(EF::D)?;
        self.gates.push(RecordedGate { a, b, r_c_offset });
        Ok(GateOutSlot {
            gate_idx,
            r_offset: r_c_offset,
        })
    }

    /// Commit a masked multiplicity polynomial `tilde_mult = mult + r_mult` (slot `stage` in `{1, 2}`:
    /// `1 = BR`, `2 = KS`), allocating `r_mult` (`mult_base.len()` base elements) PLUS `EF::D`
    /// unconditional extension-blinding elements from `aux_mask`, returning `(mult_root, r_mult_offset)`.
    pub fn commit_masked_mult<R: Rng + CryptoRng>(
        &mut self,
        stage: usize,
        mult_base: &[F],
        rng: &mut R,
    ) -> Result<(H::Output, usize), Error> {
        if stage != 1 && stage != 2 {
            return Err(err("multiplicity stage must be 1 (BR) or 2 (KS)"));
        }
        let total_r = mult_base.len() + EF::D;
        if total_r > self.usable_limit {
            return Err(err("multiplicity length exceeds aux usable limit"));
        }
        let full_len = self.full_len;
        let (r_off, r_slice) = self.alloc_slice(total_r)?;
        let evals = masked_mult_words(mult_base, r_slice, full_len);
        let b_self = blind_slot_offset(self.full_len, self.shamir_min, EF::D, stage);
        let evals = complete_aux_table(evals, self.full_len, b_self, EF::D, &mut || F::random(rng));
        let (comm, state) =
            whir::commit::<F, EF, H>(&self.params, evals).map_err(|e| err(e.to_string()))?;
        let reg = MultRegistration {
            state: Some(state),
            root: comm.root,
            expected_len: total_r,
            weights: Vec::new(),
            tilde_claim: EF::zero(),
        };
        if stage == 1 {
            self.br_mult = Some(reg);
        } else {
            self.ks_mult = Some(reg);
        }
        Ok((comm.root, r_off))
    }

    /// Finalize the evaluation weights for `tilde_br_mult` (`stage = 1`) or `tilde_ks_mult` (`stage = 2`),
    /// appending the unconditional `EF::monomial(d)` blinding weights and returning
    /// `tilde_claim = <tilde_mult, ext_weights>` (100% unconditionally uniform in `EF`!).
    pub fn set_mult_weights(&mut self, stage: usize, weights: Vec<EF>) -> Result<EF, Error> {
        let reg = match stage {
            1 => self.br_mult.as_mut().ok_or_else(|| err("missing br_mult"))?,
            2 => self.ks_mult.as_mut().ok_or_else(|| err("missing ks_mult"))?,
            _ => return Err(err("invalid mult stage")),
        };
        let st = reg.state.as_ref().ok_or_else(|| err("missing mult state"))?;
        let weights = extend_mult_weights(weights, EF::zero(), F::one());
        if weights.len() != reg.expected_len || weights.len() > self.usable_limit {
            return Err(err("mult weights length mismatch or exceeds usable limit"));
        }
        let tilde_claim = EF::dot_base(&weights, &st.evals[..weights.len()]);
        reg.weights = weights;
        reg.tilde_claim = tilde_claim;
        Ok(tilde_claim)
    }

    /// Conclude the entire `Protocol-14` auxiliary HVZK batch:
    /// 1. Append the 3 perfect-HVZK triangular dummy gates and commit `tilde_gate_c = gate_c + r_C`.
    /// 2. Batch all recorded linear identities (`<gate_c, lin_gate_w> + <aux, lin_aux_w> + C = 0`).
    /// 3. Run the HyperPlonk-masked scalar ZeroCheck on `A*B - (tilde_C - R_C) = 0`.
    /// 4. Open `[aux_mask, tilde_br_mult, tilde_ks_mult, tilde_gate_c]` in ONE 4-root ZK-WHIR proof.
    pub fn finish<R: Rng + CryptoRng>(
        mut self,
        parent: &mut Transcript<F>,
        rng: &mut R,
    ) -> Result<AuxBatchProof<F, EF, H::Output>, Error> {
        if !aux_equations_fit(self.linear_eqs.len() as u64) {
            return Err(err("AuxZkBatch linear equation budget exceeded"));
        }
        // 1. Append 4 perfect-HVZK triangular dummy gates:
        //    j1: (u1, 0, 0), j2: (0, u2, 0), j3: (1, u3, u3), j4: (0, 0, 0)
        //    5x5 Jacobian of (y_lin_gate, A_z, B_z, tilde_C_z - R_C_z, R_C_z) wrt
        //    (r_C[j4], u1, u2, u3, r_C[j3]) has det = eq(z,j1)*eq(z,j2)*eq(z,j3)^2 != 0!
        let (u1_off, _) = self.alloc_slice(EF::D)?;
        let (u2_off, _) = self.alloc_slice(EF::D)?;
        let (u3_off, _) = self.alloc_slice(EF::D)?;
        let mut a1 = AuxExpr::zero();
        a1.add_raw_aux_ext::<F>(EF::one(), u1_off);
        self.add_mul_gate(a1, AuxExpr::zero())?;
        let mut b2 = AuxExpr::zero();
        b2.add_raw_aux_ext::<F>(EF::one(), u2_off);
        self.add_mul_gate(AuxExpr::zero(), b2)?;
        let mut b3 = AuxExpr::zero();
        b3.add_raw_aux_ext::<F>(EF::one(), u3_off);
        self.add_mul_gate(AuxExpr::constant(EF::one()), b3)?;
        let j4_slot = self.add_mul_gate(AuxExpr::zero(), AuxExpr::zero())?;

        let num_gates = self.gates.len();
        let num_gates_pow2 = num_gates.next_power_of_two().max(4);
        let gate_vars = num_gates_pow2.ilog2() as usize;
        let gate_base_len = num_gates_pow2 * EF::D;
        if gate_base_len > self.usable_limit {
            return Err(err("gate_c exceeds aux usable limit"));
        }

        // Allocate HyperPlonk mask for the `gate_vars`-round scalar ZeroCheck from `aux_mask`.
        let gate_mask_ef_len = 1 + 3 * gate_vars;
        let (gm_off, gm_slice) = self.alloc_slice(gate_mask_ef_len * EF::D)?;
        let (c0, terms, end) = decode_mask::<F, EF>(gm_slice, 0, gate_vars);
        debug_assert_eq!(end, gm_slice.len());
        let gate_mask = ZkLayerMask { c0, terms };

        // Evaluate all gates and build `tilde_gate_c`.
        let (mut a_vals, mut b_vals, mut tilde_c_vals, mut r_c_vals) = gate_columns(
            &self.aux_state.evals,
            &self.gates,
            num_gates_pow2,
            EF::zero(),
        );
        let prefix = padded_gate_words::<F, EF>(&tilde_c_vals, num_gates, self.full_len);
        let b3_off = blind_slot_offset(self.full_len, self.shamir_min, EF::D, 3);
        let gate_c_evals =
            complete_aux_table(prefix, self.full_len, b3_off, EF::D, &mut || F::random(rng));
        let (gate_c_comm, gate_c_state) =
            whir::commit::<F, EF, H>(&self.params, gate_c_evals).map_err(|e| err(e.to_string()))?;
        let gate_c_root = gate_c_comm.root;

        let br_reg = self.br_mult.take().ok_or_else(|| err("missing br_mult registration"))?;
        let ks_reg = self.ks_mult.take().ok_or_else(|| err("missing ks_mult registration"))?;
        let br_state = br_reg.state.ok_or_else(|| err("missing br_mult state"))?;
        let ks_state = ks_reg.state.ok_or_else(|| err("missing ks_mult state"))?;

        // Fork extension transcript bound to parent + all 4 roots + masked mult claims.
        parent.append_message(
            b"HasteBoots AuxZkBatch finish v1",
            &(
                self.m_pad as u64,
                self.cursor as u64,
                num_gates as u64,
                self.aux_root,
                br_reg.root,
                ks_reg.root,
                gate_c_root,
            ),
        );
        let mut child = if parent.is_classical() {
            parent
                .fork_classical_extension::<F, EF>(
                    b"HasteBoots AuxZkBatch classical child v1",
                    b"AuxZkBatch",
                )
                .map_err(|_| err("AuxZkBatch classical fork failed"))?
        } else {
            let mut seed = [0u8; 32];
            parent.get_challenge_bytes(b"HasteBoots AuxZkBatch child seed v1", &mut seed);
            let mut c = Transcript::<EF>::new_direct_extension::<F>();
            c.append_message(b"HasteBoots AuxZkBatch child seed v1", &seed);
            c
        };
        child.append_message(
            b"HasteBoots AuxZkBatch mult tilde claims v1",
            &(br_reg.tilde_claim, ks_reg.tilde_claim),
        );

        // 2. Batch all recorded linear identities with powers of `gamma_lin`,
        //    anchored by `1 * (tilde_c[j4] - r_C[j4]) == 0` so `y_lin_gate` is unconditionally uniform!
        let gamma_lin: EF = child.get_challenge(b"AuxZkBatch gamma_lin v1");
        let mut lin_aux_w = vec![EF::zero(); self.full_len];
        let mut lin_gate_w = vec![EF::zero(); self.full_len];
        for d in 0..EF::D {
            lin_gate_w[j4_slot.gate_idx * EF::D + d] += EF::monomial(d);
            lin_aux_w[j4_slot.r_offset + d] -= EF::monomial(d);
        }
        let mut lin_const = EF::zero();
        let mut gp = gamma_lin;
        let max_gate_base = num_gates * EF::D;
        for eq in &self.linear_eqs {
            lin_const += gp * eq.constant;
            for &(idx, c) in &eq.aux_terms {
                if idx >= self.usable_limit {
                    return Err(err("AuxZkBatch linear eq aux_term index out of bounds"));
                }
                lin_aux_w[idx] += gp * c;
            }
            for &(idx, c) in &eq.gate_terms {
                if idx >= max_gate_base {
                    return Err(err("AuxZkBatch linear eq gate_term index out of bounds"));
                }
                lin_gate_w[idx] += gp * c;
            }
            gp *= gamma_lin;
        }
        let y_lin_gate = EF::dot_base(&lin_gate_w, &gate_c_state.evals);
        let y_lin_aux = -(lin_const + y_lin_gate);
        debug_assert_eq!(
            EF::dot_base(&lin_aux_w, &self.aux_state.evals),
            y_lin_aux,
            "AuxZkBatch linear identity failed on prover!"
        );
        child.append_message(b"AuxZkBatch y_lin_gate v1", &y_lin_gate);

        // 3. `gate_vars`-round HyperPlonk-masked scalar ZeroCheck:
        //    sum_{x in {0,1}^{gate_vars}} eq(r_gate, x) * (A(x)*B(x) - (tilde_C(x) - R_C(x))) + rho_gate * M_gate(x).
        let r_gate: Vec<EF> = (0..gate_vars)
            .map(|_| child.get_challenge(b"AuxZkBatch gate zerocheck r"))
            .collect();
        let rho_gate: EF = child.get_challenge(b"AuxZkBatch gate zerocheck rho");
        if rho_gate.is_zero() {
            return Err(err("AuxZkBatch degenerate zero rho_gate"));
        }
        let mut eq_tbl = build_eq_table(&r_gate, EF::one());
        let mut eq = eq_tbl.as_mut_slice();
        let mut cur_a = a_vals.as_mut_slice();
        let mut cur_b = b_vals.as_mut_slice();
        let mut cur_tc = tilde_c_vals.as_mut_slice();
        let mut cur_rc = r_c_vals.as_mut_slice();

        let mut mask_prefix = gate_mask.c0;
        let mut mask_suffix = gate_suffix(&gate_mask.terms, EF::zero());
        let mut gate_sumcheck = Vec::with_capacity(gate_vars);
        let mut z_gate = Vec::with_capacity(gate_vars);
        let mut cur_claim = rho_gate * gate_mask.hypercube_sum();
        // One inversion for the entire gate sumcheck.
        let three = EF::one() + EF::one() + EF::one();
        let inv6 = (three + three).inv();
        for round in 0..gate_vars {
            let evals = gate_samples(eq, cur_a, cur_b, cur_tc, cur_rc, EF::zero());
            let term = gate_mask.terms[round];
            mask_suffix = gate_remove(mask_suffix, term);
            let mp = gate_mask.round_poly(round, mask_prefix, mask_suffix);
            let (c0, c1, c2, c3) =
                gate_cubic(evals, inv6, rho_gate, (mp.c0, mp.c1, mp.c2, mp.c3));
            let emitted = CubicPoly { c0, c1, c2, c3 };
            debug_assert_eq!(emitted.boolean_sum(), cur_claim);
            child.append_message(b"AuxZkBatch gate sc poly v1", &(round as u64, &emitted));
            let z_r: EF = child.get_challenge(b"AuxZkBatch gate sc z");
            cur_claim = emitted.eval(z_r);
            mask_prefix = gate_advance(mask_prefix, term, z_r);
            gate_sumcheck.push(emitted);
            z_gate.push(z_r);
            (eq, cur_a, cur_b, cur_tc, cur_rc) = gate_step(eq, cur_a, cur_b, cur_tc, cur_rc, z_r);
        }
        let gate_terminal = [cur_a[0], cur_b[0], cur_tc[0], cur_rc[0]];
        child.append_message(b"AuxZkBatch gate terminal v1", &gate_terminal);

        // 4. Fold all claims on `aux_mask` (root 0) and `gate_c` (root 3) using `gamma_fold`.
        let gamma_fold: EF = child.get_challenge(b"AuxZkBatch root fold gamma v1");
        let eq_z = build_eq_table(&z_gate, EF::one());

        // Root 0 (`aux_mask`): combine 6 claims:
        //   0: lin_aux_w == y_lin_aux
        //   1: w_A(z_gate) == A_z - A_pub(z_gate)
        //   2: w_B(z_gate) == B_z - B_pub(z_gate)
        //   3: w_R_C(z_gate) == R_C_z
        //   4: w_M_gate(z_gate) == M_gate_z
        //   5: w_M_sum_gate == claim_0 / rho_gate
        let g1 = gamma_fold;
        let g2 = g1 * gamma_fold;
        let g3 = g2 * gamma_fold;
        let g4 = g3 * gamma_fold;
        let g5 = g4 * gamma_fold;

        let mut w0 = lin_aux_w;
        let mut a_pub_z = EF::zero();
        let mut b_pub_z = EF::zero();
        for (j, g) in self.gates.iter().enumerate() {
            let ez = eq_z[j];
            a_pub_z += ez * g.a.constant;
            for &(idx, c) in &g.a.aux_terms {
                if idx >= self.usable_limit {
                    return Err(err("AuxZkBatch gate.a aux_term index out of bounds"));
                }
                w0[idx] += g1 * ez * c;
            }
            b_pub_z += ez * g.b.constant;
            for &(idx, c) in &g.b.aux_terms {
                if idx >= self.usable_limit {
                    return Err(err("AuxZkBatch gate.b aux_term index out of bounds"));
                }
                w0[idx] += g2 * ez * c;
            }
            for d in 0..EF::D {
                w0[g.r_c_offset + d] += g3 * ez * EF::monomial(d);
            }
        }
        let m_eval_w = ZkLayerMask::<EF>::eval_weights(&z_gate);
        let m_sum_w = ZkLayerMask::<EF>::sum_weights(gate_vars);
        for (c_idx, (&ew, &sw)) in m_eval_w.iter().zip(&m_sum_w).enumerate() {
            let base = gm_off + c_idx * EF::D;
            let combined = g4 * ew + g5 * sw;
            for d in 0..EF::D {
                w0[base + d] += combined * EF::monomial(d);
            }
        }
        let eq_rz: EF = r_gate
            .iter()
            .zip(&z_gate)
            .fold(EF::one(), |acc, (&a, &b)| acc * eq_scalar(a, b));
        let claim_0 = gate_sumcheck[0].boolean_sum();
        let m_gate_z = (cur_claim - eq_rz * (gate_terminal[0] * gate_terminal[1] - (gate_terminal[2] - gate_terminal[3])))
            * rho_gate.inv();
        let c0 = y_lin_aux
            + g1 * (gate_terminal[0] - a_pub_z)
            + g2 * (gate_terminal[1] - b_pub_z)
            + g3 * gate_terminal[3]
            + g4 * m_gate_z
            + g5 * (claim_0 * rho_gate.inv());

        // Root 1 (`br_mult`) and Root 2 (`ks_mult`): pad weights to `full_len`.
        let mut w1 = vec![EF::zero(); self.full_len];
        w1[..br_reg.weights.len()].copy_from_slice(&br_reg.weights);
        let c1 = br_reg.tilde_claim;

        let mut w2 = vec![EF::zero(); self.full_len];
        w2[..ks_reg.weights.len()].copy_from_slice(&ks_reg.weights);
        let c2 = ks_reg.tilde_claim;

        // Root 3 (`gate_c`): combine `lin_gate_w == y_lin_gate` + `gamma_fold * eq_gate(z) == tilde_C_z`.
        let mut w3 = lin_gate_w;
        for j in 0..num_gates_pow2 {
            let scaled = g1 * eq_z[j];
            for d in 0..EF::D {
                w3[j * EF::D + d] += scaled * EF::monomial(d);
            }
        }
        let c3 = y_lin_gate + g1 * gate_terminal[2];

        // Put `1` (`EF::monomial(d)`) on each stage's dedicated cross-eval blinding slot `B_s`!
        let mut stage_weights = [w0, w1, w2, w3];
        for s in 0..4 {
            let bo = blind_slot_offset(self.full_len, self.shamir_min, EF::D, s);
            for d in 0..EF::D {
                stage_weights[s][bo + d] = EF::monomial(d);
            }
        }
        let diag_claims = [c0, c1, c2, c3];
        let states: [&WhirState<F, H>; 4] = [&self.aux_state, &br_state, &ks_state, &gate_c_state];

        // Compute the 12 off-diagonal uniform cross-evals `c_{u, s}` (`u != s`).
        let mut cross_evals = Vec::with_capacity(12);
        let mut full_cs = [[EF::zero(); 4]; 4];
        for u in 0..4 {
            for s in 0..4 {
                if u == s {
                    full_cs[u][s] = diag_claims[u];
                } else {
                    let cv = EF::dot_base(&stage_weights[s], &states[u].evals);
                    full_cs[u][s] = cv;
                    cross_evals.push(cv);
                }
            }
        }
        child.append_message(b"AuxZkBatch cross evals v1", &cross_evals);
        let beta: EF = child.get_challenge(b"AuxZkBatch stage beta v1");
        let b0_p = EF::one();
        let b1_p = beta;
        let b2_p = b1_p * beta;
        let b3_p = b2_p * beta;

        use rayon::prelude::*;
        let mut combined_weights = vec![EF::zero(); self.full_len];
        combined_weights
            .par_iter_mut()
            .enumerate()
            .for_each(|(i, dst)| {
                *dst = b0_p * stage_weights[0][i]
                    + b1_p * stage_weights[1][i]
                    + b2_p * stage_weights[2][i]
                    + b3_p * stage_weights[3][i];
            });
        let combined_claims: Vec<EF> = (0..4)
            .map(|u| {
                b0_p * full_cs[u][0]
                    + b1_p * full_cs[u][1]
                    + b2_p * full_cs[u][2]
                    + b3_p * full_cs[u][3]
            })
            .collect();

        let shared_proof = whir::prove_shared_multi_root_zk::<F, EF, H, R>(
            &self.params,
            &mut child,
            &states,
            combined_weights,
            &combined_claims,
            rng,
        )
        .map_err(|e| err(e.to_string()))?;

        if parent.is_classical() {
            parent
                .finish_classical_child(&mut child)
                .map_err(|_| err("AuxZkBatch classical child finish failed"))?;
        }

        Ok(AuxBatchProof {
            aux_mask_root: self.aux_root,
            gate_c_root,
            y_lin_gate,
            gate_sumcheck,
            gate_terminal,
            cross_evals,
            shared_proof,
        })
    }
}

/// Verifier-side batched auxiliary HVZK session mirroring `AuxZkProver` cursor-for-cursor.
pub struct AuxZkVerifier<F: Field, EF: Field, H: Hash + Send + Sync> {
    params: WhirParams<F, EF>,
    m_pad: usize,
    full_len: usize,
    shamir_min: usize,
    usable_limit: usize,
    cursor: usize,
    aux_root: H::Output,
    linear_eqs: Vec<AuxExpr<EF>>,
    gates: Vec<RecordedGate<EF>>,
    br_mult: Option<(H::Output, usize, Vec<EF>, EF)>,
    ks_mult: Option<(H::Output, usize, Vec<EF>, EF)>,
}

impl<F, EF, H> AuxZkVerifier<F, EF, H>
where
    F: NTTField + Serialize,
    EF: AbstractExtensionField<F> + Serialize,
    H: Hash + Send + Sync,
{
    /// Initialize verifier session bound to the upfront `aux_mask_root`.
    pub fn new(
        m_pad: usize,
        blowup: usize,
        initial_queries: usize,
        pow_bits: usize,
        aux_root: H::Output,
    ) -> Result<Self, Error> {
        let params = aux_whir_params::<F, EF>(m_pad, blowup, initial_queries, pow_bits)?;
        let full_len = 1usize << m_pad;
        let shamir_min = shamir_tail_len(initial_queries);
        if full_len <= shamir_min + 4 * EF::D {
            return Err(err("aux m_pad too small for Shamir hiding tail"));
        }
        let b0 = blind_slot_offset(full_len, shamir_min, EF::D, 0);
        Ok(Self {
            params,
            m_pad,
            full_len,
            shamir_min,
            usable_limit: b0,
            cursor: 0,
            aux_root,
            linear_eqs: Vec::new(),
            gates: Vec::new(),
            br_mult: None,
            ks_mult: None,
        })
    }

    /// Allocate `len` base-field indices from `aux_mask` (must match prover's exact order).
    pub fn alloc_base(&mut self, len: usize) -> Result<usize, Error> {
        reserve_aux(&mut self.cursor, len, self.usable_limit).map_err(|e| match e {
            AuxCursorError::Overflow => err("aux_mask cursor overflow"),
            AuxCursorError::Capacity(_) => err("aux_mask verifier capacity exceeded"),
        })
    }

    /// Allocate `EF::D` base-field indices for one extension-field OTP.
    pub fn alloc_ext(&mut self) -> Result<usize, Error> {
        self.alloc_base(EF::D)
    }

    /// Register a blinded base-field vector received on the wire.
    pub fn register_blinded_base_vec(&mut self, masked: Vec<F>) -> Result<BaseOtpSlot<F>, Error> {
        let offset = self.alloc_base(masked.len())?;
        Ok(BaseOtpSlot { offset, masked })
    }

    /// Register a blinded extension-field element received on the wire.
    pub fn register_blinded_ext(&mut self, masked: EF) -> Result<ExtOtpSlot<EF>, Error> {
        let offset = self.alloc_ext()?;
        Ok(ExtOtpSlot { offset, masked })
    }

    /// Reserve the exact `PackedZeroMask` offset for `shape`.
    pub fn alloc_packed_zero_mask(&mut self, shape: &PackedShape<F>) -> Result<usize, Error> {
        let (_, _, total, _) = zk_mask::mask_geometry(shape).map_err(|e| err(e.to_string()))?;
        self.alloc_base(total)
    }

    /// Reserve the exact `ZkLayerMask` offset for `num_layers` layers (`1..=num_layers`).
    pub fn alloc_gkr_layer_masks(&mut self, num_layers: usize) -> Result<usize, Error> {
        let len = layer_mask_len(num_layers, EF::D).ok_or_else(|| err("GKR mask size overflow"))?;
        self.alloc_base(len)
    }

    /// Record a linear identity `expr == 0`.
    pub fn add_zero_eq(&mut self, expr: AuxExpr<EF>) {
        self.linear_eqs.push(expr);
    }

    /// Record a `BlindedLinearCheck` emitted by a blinded deferred PCS verifier.
    pub fn add_blinded_linear_check(&mut self, chk: BlindedLinearCheck<F>) -> Result<(), Error> {
        if chk.rhs.len() != EF::D {
            return Err(err("BlindedLinearCheck rhs dimension mismatch"));
        }
        let mut expr = AuxExpr::constant(-EF::from_base_slice(&chk.rhs));
        for (idx, coeff_base) in chk.terms {
            if coeff_base.len() != EF::D {
                return Err(err("BlindedLinearCheck term dimension mismatch"));
            }
            expr.add_raw_aux(EF::from_base_slice(&coeff_base), idx);
        }
        self.linear_eqs.push(expr);
        Ok(())
    }

    /// Record a degree-2 multiplication gate `c = a * b`.
    pub fn add_mul_gate(&mut self, a: AuxExpr<EF>, b: AuxExpr<EF>) -> Result<GateOutSlot, Error> {
        if !a.gate_terms.is_empty() || !b.gate_terms.is_empty() {
            return Err(err("mul gate inputs must not reference gate outputs"));
        }
        let gate_idx = self.gates.len();
        let r_c_offset = self.alloc_ext()?;
        self.gates.push(RecordedGate { a, b, r_c_offset });
        Ok(GateOutSlot {
            gate_idx,
            r_offset: r_c_offset,
        })
    }

    /// Register a committed masked multiplicity root (`stage = 1` BR, `2` KS), reserving its
    /// `r_mult` (`mult_len + EF::D` base elements) OTP offset in `aux_mask`.
    pub fn register_masked_mult(
        &mut self,
        stage: usize,
        root: H::Output,
        mult_len: usize,
    ) -> Result<usize, Error> {
        if stage != 1 && stage != 2 {
            return Err(err("multiplicity stage must be 1 (BR) or 2 (KS)"));
        }
        let total_r = mult_len + EF::D;
        if total_r > self.usable_limit {
            return Err(err("multiplicity length exceeds aux usable limit"));
        }
        let r_off = self.alloc_base(total_r)?;
        if stage == 1 {
            self.br_mult = Some((root, total_r, Vec::new(), EF::zero()));
        } else {
            self.ks_mult = Some((root, total_r, Vec::new(), EF::zero()));
        }
        Ok(r_off)
    }

    /// Record the evaluation weights and claimed `tilde_claim` for `tilde_br_mult` (`stage = 1`)
    /// or `tilde_ks_mult` (`stage = 2`), appending the unconditional `EF::monomial(d)` blinding weights.
    pub fn set_mult_weights(
        &mut self,
        stage: usize,
        weights: Vec<EF>,
        tilde_claim: EF,
    ) -> Result<(), Error> {
        let weights = extend_mult_weights(weights, EF::zero(), F::one());
        if weights.len() > self.usable_limit {
            return Err(err("mult weights exceed usable limit"));
        }
        match stage {
            1 => {
                let reg = self.br_mult.as_mut().ok_or_else(|| err("missing br_mult"))?;
                if weights.len() != reg.1 {
                    return Err(err("br_mult weights length mismatch"));
                }
                reg.2 = weights;
                reg.3 = tilde_claim;
            }
            2 => {
                let reg = self.ks_mult.as_mut().ok_or_else(|| err("missing ks_mult"))?;
                if weights.len() != reg.1 {
                    return Err(err("ks_mult weights length mismatch"));
                }
                reg.2 = weights;
                reg.3 = tilde_claim;
            }
            _ => return Err(err("invalid mult stage")),
        }
        Ok(())
    }

    /// Verify the entire batched auxiliary HVZK proof (linear identities, 3-gate ZeroCheck,
    /// and the single 4-root `SharedMultiRootProof`).
    pub fn verify(
        mut self,
        parent: &mut Transcript<F>,
        proof: &AuxBatchProof<F, EF, H::Output>,
    ) -> Result<(), Error> {
        if !aux_equations_fit(self.linear_eqs.len() as u64) {
            return Err(err("AuxZkBatch linear equation budget exceeded"));
        }
        if proof.aux_mask_root != self.aux_root {
            return Err(err("AuxZkBatch aux_mask_root mismatch"));
        }
        if proof.cross_evals.len() != 12 {
            return Err(err("AuxZkBatch cross_evals length mismatch"));
        }

        // Append the exact same 4 triangular dummy gates.
        let u1_off = self.alloc_ext()?;
        let u2_off = self.alloc_ext()?;
        let u3_off = self.alloc_ext()?;
        let mut a1 = AuxExpr::zero();
        a1.add_raw_aux_ext::<F>(EF::one(), u1_off);
        self.add_mul_gate(a1, AuxExpr::zero())?;
        let mut b2 = AuxExpr::zero();
        b2.add_raw_aux_ext::<F>(EF::one(), u2_off);
        self.add_mul_gate(AuxExpr::zero(), b2)?;
        let mut b3 = AuxExpr::zero();
        b3.add_raw_aux_ext::<F>(EF::one(), u3_off);
        self.add_mul_gate(AuxExpr::constant(EF::one()), b3)?;
        let j4_slot = self.add_mul_gate(AuxExpr::zero(), AuxExpr::zero())?;

        let num_gates = self.gates.len();
        let num_gates_pow2 = num_gates.next_power_of_two().max(4);
        let gate_vars = num_gates_pow2.ilog2() as usize;
        if num_gates_pow2 * EF::D > self.usable_limit {
            return Err(err("gate_c exceeds aux usable limit"));
        }
        if proof.gate_sumcheck.len() != gate_vars {
            return Err(err("AuxZkBatch gate sumcheck round count mismatch"));
        }

        let gm_off = self.alloc_base((1 + 3 * gate_vars) * EF::D)?;

        let (br_root, br_exp_len, br_weights, br_tilde_claim) =
            self.br_mult.take().ok_or_else(|| err("missing br_mult"))?;
        let (ks_root, ks_exp_len, ks_weights, ks_tilde_claim) =
            self.ks_mult.take().ok_or_else(|| err("missing ks_mult"))?;
        if br_weights.len() != br_exp_len || ks_weights.len() != ks_exp_len {
            return Err(err("AuxZkBatch mult weights not finalized"));
        }

        parent.append_message(
            b"HasteBoots AuxZkBatch finish v1",
            &(
                self.m_pad as u64,
                self.cursor as u64,
                num_gates as u64,
                self.aux_root,
                br_root,
                ks_root,
                proof.gate_c_root,
            ),
        );
        let mut child = if parent.is_classical() {
            parent
                .fork_classical_extension::<F, EF>(
                    b"HasteBoots AuxZkBatch classical child v1",
                    b"AuxZkBatch",
                )
                .map_err(|_| err("AuxZkBatch classical fork failed"))?
        } else {
            let mut seed = [0u8; 32];
            parent.get_challenge_bytes(b"HasteBoots AuxZkBatch child seed v1", &mut seed);
            let mut c = Transcript::<EF>::new_direct_extension::<F>();
            c.append_message(b"HasteBoots AuxZkBatch child seed v1", &seed);
            c
        };
        child.append_message(
            b"HasteBoots AuxZkBatch mult tilde claims v1",
            &(br_tilde_claim, ks_tilde_claim),
        );

        let gamma_lin: EF = child.get_challenge(b"AuxZkBatch gamma_lin v1");
        let mut lin_aux_w = vec![EF::zero(); self.full_len];
        let mut lin_gate_w = vec![EF::zero(); self.full_len];
        for d in 0..EF::D {
            lin_gate_w[j4_slot.gate_idx * EF::D + d] += EF::monomial(d);
            lin_aux_w[j4_slot.r_offset + d] -= EF::monomial(d);
        }
        let mut lin_const = EF::zero();
        let mut gp = gamma_lin;
        let max_gate_base = num_gates * EF::D;
        for eq in &self.linear_eqs {
            lin_const += gp * eq.constant;
            for &(idx, c) in &eq.aux_terms {
                if idx >= self.usable_limit {
                    return Err(err("AuxZkBatch linear eq aux_term index out of bounds"));
                }
                lin_aux_w[idx] += gp * c;
            }
            for &(idx, c) in &eq.gate_terms {
                if idx >= max_gate_base {
                    return Err(err("AuxZkBatch linear eq gate_term index out of bounds"));
                }
                lin_gate_w[idx] += gp * c;
            }
            gp *= gamma_lin;
        }
        let y_lin_aux = -(lin_const + proof.y_lin_gate);
        child.append_message(b"AuxZkBatch y_lin_gate v1", &proof.y_lin_gate);

        let r_gate: Vec<EF> = (0..gate_vars)
            .map(|_| child.get_challenge(b"AuxZkBatch gate zerocheck r"))
            .collect();
        let rho_gate: EF = child.get_challenge(b"AuxZkBatch gate zerocheck rho");
        if rho_gate.is_zero() {
            return Err(err("AuxZkBatch degenerate zero rho_gate"));
        }

        let claim_0 = proof.gate_sumcheck[0].boolean_sum();
        let mut cur_claim = claim_0;
        let mut z_gate = Vec::with_capacity(gate_vars);
        for (round, poly) in proof.gate_sumcheck.iter().enumerate() {
            if poly.boolean_sum() != cur_claim {
                return Err(err("AuxZkBatch gate sumcheck recurrence failed"));
            }
            child.append_message(b"AuxZkBatch gate sc poly v1", &(round as u64, poly));
            let z_r: EF = child.get_challenge(b"AuxZkBatch gate sc z");
            cur_claim = poly.eval(z_r);
            z_gate.push(z_r);
        }
        child.append_message(b"AuxZkBatch gate terminal v1", &proof.gate_terminal);

        let gamma_fold: EF = child.get_challenge(b"AuxZkBatch root fold gamma v1");
        let eq_z = build_eq_table(&z_gate, EF::one());
        let g1 = gamma_fold;
        let g2 = g1 * gamma_fold;
        let g3 = g2 * gamma_fold;
        let g4 = g3 * gamma_fold;
        let g5 = g4 * gamma_fold;

        let mut w0 = lin_aux_w;
        let mut a_pub_z = EF::zero();
        let mut b_pub_z = EF::zero();
        for (j, g) in self.gates.iter().enumerate() {
            let ez = eq_z[j];
            a_pub_z += ez * g.a.constant;
            for &(idx, c) in &g.a.aux_terms {
                if idx >= self.usable_limit {
                    return Err(err("AuxZkBatch gate.a aux_term index out of bounds"));
                }
                w0[idx] += g1 * ez * c;
            }
            b_pub_z += ez * g.b.constant;
            for &(idx, c) in &g.b.aux_terms {
                if idx >= self.usable_limit {
                    return Err(err("AuxZkBatch gate.b aux_term index out of bounds"));
                }
                w0[idx] += g2 * ez * c;
            }
            for d in 0..EF::D {
                w0[g.r_c_offset + d] += g3 * ez * EF::monomial(d);
            }
        }
        let m_eval_w = ZkLayerMask::<EF>::eval_weights(&z_gate);
        let m_sum_w = ZkLayerMask::<EF>::sum_weights(gate_vars);
        for (c_idx, (&ew, &sw)) in m_eval_w.iter().zip(&m_sum_w).enumerate() {
            let base = gm_off + c_idx * EF::D;
            let combined = g4 * ew + g5 * sw;
            for d in 0..EF::D {
                w0[base + d] += combined * EF::monomial(d);
            }
        }
        let eq_rz: EF = r_gate
            .iter()
            .zip(&z_gate)
            .fold(EF::one(), |acc, (&a, &b)| acc * eq_scalar(a, b));
        let m_gate_z = (cur_claim
            - eq_rz
                * (proof.gate_terminal[0] * proof.gate_terminal[1]
                    - (proof.gate_terminal[2] - proof.gate_terminal[3])))
            * rho_gate.inv();
        let c0 = y_lin_aux
            + g1 * (proof.gate_terminal[0] - a_pub_z)
            + g2 * (proof.gate_terminal[1] - b_pub_z)
            + g3 * proof.gate_terminal[3]
            + g4 * m_gate_z
            + g5 * (claim_0 * rho_gate.inv());

        let mut w1 = vec![EF::zero(); self.full_len];
        w1[..br_weights.len()].copy_from_slice(&br_weights);
        let c1 = br_tilde_claim;

        let mut w2 = vec![EF::zero(); self.full_len];
        w2[..ks_weights.len()].copy_from_slice(&ks_weights);
        let c2 = ks_tilde_claim;

        let mut w3 = lin_gate_w;
        for j in 0..num_gates_pow2 {
            let scaled = g1 * eq_z[j];
            for d in 0..EF::D {
                w3[j * EF::D + d] += scaled * EF::monomial(d);
            }
        }
        let c3 = proof.y_lin_gate + g1 * proof.gate_terminal[2];

        let mut stage_weights = [w0, w1, w2, w3];
        for s in 0..4 {
            let bo = blind_slot_offset(self.full_len, self.shamir_min, EF::D, s);
            for d in 0..EF::D {
                stage_weights[s][bo + d] = EF::monomial(d);
            }
        }
        let diag_claims = [c0, c1, c2, c3];
        let mut full_cs = [[EF::zero(); 4]; 4];
        let mut cursor_c = 0usize;
        for u in 0..4 {
            for s in 0..4 {
                if u == s {
                    full_cs[u][s] = diag_claims[u];
                } else {
                    full_cs[u][s] = proof.cross_evals[cursor_c];
                    cursor_c += 1;
                }
            }
        }
        child.append_message(b"AuxZkBatch cross evals v1", &proof.cross_evals);
        let beta: EF = child.get_challenge(b"AuxZkBatch stage beta v1");
        let b0_p = EF::one();
        let b1_p = beta;
        let b2_p = b1_p * beta;
        let b3_p = b2_p * beta;

        use rayon::prelude::*;
        let mut combined_weights = vec![EF::zero(); self.full_len];
        combined_weights
            .par_iter_mut()
            .enumerate()
            .for_each(|(i, dst)| {
                *dst = b0_p * stage_weights[0][i]
                    + b1_p * stage_weights[1][i]
                    + b2_p * stage_weights[2][i]
                    + b3_p * stage_weights[3][i];
            });
        let combined_claims: Vec<EF> = (0..4)
            .map(|u| {
                b0_p * full_cs[u][0]
                    + b1_p * full_cs[u][1]
                    + b2_p * full_cs[u][2]
                    + b3_p * full_cs[u][3]
            })
            .collect();

        let commitments = [
            Commitment { root: self.aux_root },
            Commitment { root: br_root },
            Commitment { root: ks_root },
            Commitment { root: proof.gate_c_root },
        ];
        whir::verify_shared_multi_root_zk::<F, EF, H, _>(
            &self.params,
            &mut child,
            &commitments,
            &combined_claims,
            &proof.shared_proof,
            |all_alphas| {
                // Fold `combined_weights` over `all_alphas` (`m_pad - final_vars` rounds) -> `2^{final_vars}` cube.
                let mut w = combined_weights.clone();
                for &alpha in all_alphas {
                    let half = w.len() / 2;
                    for i in 0..half {
                        w[i] = w[2 * i] + alpha * (w[2 * i + 1] - w[2 * i]);
                    }
                    w.truncate(half);
                }
                Ok(w)
            },
        )
        .map_err(|e| err(e.to_string()))?;

        if parent.is_classical() {
            parent
                .finish_classical_child(&mut child)
                .map_err(|_| err("AuxZkBatch classical child finish failed"))?;
        }
        Ok(())
    }
}

fn mask_word<F: Field, T: AbstractExtensionField<F>>(xs: &[F], pos: usize) -> (T, usize) {
    let end = pos + T::D;
    (T::from_base_slice(&xs[pos..end]), end)
}

fn decode_mask<F: Field, T: AbstractExtensionField<F>>(
    xs: &[F],
    start: usize,
    count: usize,
) -> (T, Vec<[T; 3]>, usize) {
    let (c0, mut pos) = mask_word::<F, T>(xs, start);
    let mut terms = Vec::with_capacity(count);
    while terms.len() < count {
        let (a, next) = mask_word::<F, T>(xs, pos);
        let (b, next) = mask_word::<F, T>(xs, next);
        let (d, next) = mask_word::<F, T>(xs, next);
        terms.push([a, b, d]);
        pos = next;
    }
    (c0, terms, pos)
}

fn layer_mask_len(layers: usize, width: usize) -> Option<usize> {
    // Sum of 1 + 3*k over k = 1..=layers, in base words.
    let Some(slope) = layers.checked_mul(3) else {
        return None;
    };
    let Some(span) = slope.checked_add(5) else {
        return None;
    };
    let Some(twice) = layers.checked_mul(span) else {
        return None;
    };
    (twice / 2).checked_mul(width)
}

fn decode_layers<F: Field, T: AbstractExtensionField<F>>(
    xs: &[F],
    count: usize,
) -> Vec<ZkLayerMask<T>> {
    let mut masks = Vec::with_capacity(count);
    let mut pos = 0;
    while masks.len() < count {
        let (c0, terms, end) = decode_mask::<F, T>(xs, pos, masks.len() + 1);
        masks.push(ZkLayerMask { c0, terms });
        pos = end;
    }
    masks
}

fn gate_suffix<T>(terms: &[[T; 3]], mut sum: T) -> T
where
    T: Copy + core::ops::Add<Output = T>,
{
    let mut j = 0;
    while j < terms.len() {
        let term = terms[j];
        sum = sum + (term[0] + term[1] + term[2]);
        j += 1;
    }
    sum
}

fn gate_remove<T>(suffix: T, term: [T; 3]) -> T
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Sub<Output = T>,
{
    suffix - (term[0] + term[1] + term[2])
}

fn gate_advance<T>(prefix: T, term: [T; 3], z: T) -> T
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Mul<Output = T>,
{
    prefix + z * (term[0] + z * (term[1] + z * term[2]))
}

/// Interpolate at 0, 1, 2, 3 and add the scaled cubic mask.
fn gate_cubic<T>(y: [T; 4], inv6: T, rho: T, mask: (T, T, T, T)) -> (T, T, T, T)
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Sub<Output = T> + core::ops::Mul<Output = T>,
{
    let inv3 = inv6 + inv6;
    let inv2 = inv3 + inv6;
    let d1 = y[1] - y[0];
    let d2 = (y[2] - y[1]) - d1;
    let d3 = ((y[3] - y[2]) - (y[2] - y[1])) - d2;
    // Expand y0 + d1*x + d2*x*(x-1)/2 + d3*x*(x-1)*(x-2)/6.
    let d2_half = d2 * inv2;
    let c1 = d1 - d2_half + d3 * inv3;
    let c2 = d2_half - d3 * inv2;
    let c3 = d3 * inv6;
    (
        y[0] + rho * mask.0,
        c1 + rho * mask.1,
        c2 + rho * mask.2,
        c3 + rho * mask.3,
    )
}

/// Helper: add a `PackedZeroMask` lane linear constraint into `AuxExpr`:
/// adds `scale * mask_final[lane]` from `aux_mask[mask_off..mask_off+total]`.
pub fn add_packed_zero_mask_lane<F: algebra::PrimeField, EF: AbstractExtensionField<F>>(
    expr: &mut AuxExpr<EF>,
    scale: EF,
    mask_off: usize,
    shape: &PackedShape<F>,
    challenges: &MaskTranscriptChallenges<F>,
    lane: usize,
) -> Result<(), Error> {
    let w = zk_mask::terminal_mask_weights_lane(shape, challenges, lane)
        .map_err(|e| err(e.to_string()))?;
    for (i, &wi) in w.iter().enumerate() {
        if !wi.is_zero() {
            expr.add_raw_aux(scale * wi, mask_off + i);
        }
    }
    Ok(())
}

/// Helper: add `scale * g_k(rho)` (for layer `layer_idx` in `0..num_layers`, `k = layer_idx + 1`)
/// from a contiguous `ZkLayerMask` block starting at `masks_off`.
pub fn add_gkr_layer_mask_eval<F: Field, EF: AbstractExtensionField<F>>(
    expr: &mut AuxExpr<EF>,
    scale: EF,
    masks_off: usize,
    layer_idx: usize,
    rho: &[EF],
) {
    let k = layer_idx + 1;
    let prev_ef: usize = (1..k).map(|j| 1 + 3 * j).sum();
    let base = masks_off + prev_ef * EF::D;
    let w = ZkLayerMask::<EF>::eval_weights(rho);
    for (i, &wi) in w.iter().enumerate() {
        expr.add_raw_aux_ext::<F>(scale * wi, base + i * EF::D);
    }
}

/// Helper: add `scale * sum_{x in {0,1}^k} g_k(x)` (for `layer_idx`, `k = layer_idx + 1`)
/// from a contiguous `ZkLayerMask` block starting at `masks_off`.
pub fn add_gkr_layer_mask_sum<F: Field, EF: AbstractExtensionField<F>>(
    expr: &mut AuxExpr<EF>,
    scale: EF,
    masks_off: usize,
    layer_idx: usize,
) {
    let k = layer_idx + 1;
    let prev_ef: usize = (1..k).map(|j| 1 + 3 * j).sum();
    let base = masks_off + prev_ef * EF::D;
    let w = ZkLayerMask::<EF>::sum_weights(k);
    for (i, &wi) in w.iter().enumerate() {
        expr.add_raw_aux_ext::<F>(scale * wi, base + i * EF::D);
    }
}
