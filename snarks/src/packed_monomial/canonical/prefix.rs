//! Query construction and terminal evaluations for the shared V17 proof.
use super::*;
use algebra::matrix_weighted::Matrix;

fn check_widths<F>(group: &[Vec<F>], width: usize) -> Result<(), Error> {
    let mut j = 0;
    while j < group.len() {
        if group[j].len() != width {
            return Err(error("prefix monomial proof shape mismatch"));
        }
        j += 1;
    }
    Ok(())
}

fn check_rows<F>(
    rows: &[Vec<Vec<F>>],
    gates: usize,
    count: usize,
    width: usize,
) -> Result<(), Error> {
    if rows.len() != gates {
        return Err(error("prefix monomial proof shape mismatch"));
    }
    let mut g = 0;
    while g < gates {
        if rows[g].len() != count {
            return Err(error("prefix monomial proof shape mismatch"));
        }
        check_widths(&rows[g], width)?;
        g += 1;
    }
    Ok(())
}

pub(super) fn checked_groups<F>(
    proof: &FusedPrefixMonomialProof<F>,
    gates: usize,
    digits: usize,
    rounds: usize,
    width: usize,
) -> Result<(), Error> {
    check_rows(&proof.co2d_gt_ntt_values, gates, rounds, width)?;
    check_rows(&proof.digit_a_ntt_values, gates, digits, width)?;
    check_rows(&proof.digit_b_ntt_values, gates, digits, width)
}

fn sum_pair<F: PrimeField>(width: usize, p: &MatrixPair<F>) -> Result<MatrixPair<F>, Error> {
    p.validate(width).map_err(convert)?;
    let mut cells = Vec::with_capacity(width * width);
    let mut i = 0;
    while i < width * width {
        cells.push(p.zero.values()[i] + p.one.values()[i]);
        i += 1;
    }
    let sum = Matrix::new(width, cells).map_err(convert)?;
    Ok(MatrixPair {
        zero: sum.clone(),
        one: sum,
    })
}

/// One query per highest differing round bit. Lower round bits sum both
/// branches, the differing bit selects zero, and higher bits stay fixed.
pub fn prefix_gt_round_queries<F: PrimeField>(
    poly_size: usize,
    padded_rounds: usize,
    width: usize,
    base_q: &[MatrixPair<F>],
) -> Result<Vec<Vec<MatrixPair<F>>>, Error> {
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    if base_q.len() != c_vars + r_vars + 1 {
        return Err(error("prefix_gt_round_queries variable count mismatch"));
    }
    let zero = Matrix::diagonal(width, F::zero()).map_err(convert)?;
    let mut low = base_q[..c_vars].to_vec();
    let mut queries = Vec::with_capacity(r_vars);
    let mut i = c_vars;
    while i < c_vars + r_vars {
        let mut query = low.clone();
        query.push(MatrixPair {
            zero: base_q[i].one.clone(),
            one: zero.clone(),
        });
        query.extend_from_slice(&base_q[i + 1..]);
        queries.push(query);
        low.push(sum_pair(width, &base_q[i])?);
        i += 1;
    }
    Ok(queries)
}

/// Sum the contribution of every round at the given coefficient and half.
pub fn sum_all_rounds_query<F: PrimeField>(
    poly_size: usize,
    padded_rounds: usize,
    width: usize,
    q_poly: &[MatrixPair<F>],
    q_half: &MatrixPair<F>,
) -> Result<Vec<MatrixPair<F>>, Error> {
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    if q_poly.len() != c_vars {
        return Err(error("sum_all_rounds_query variable count mismatch"));
    }
    let id = Matrix::identity(width).map_err(convert)?;
    let sum = MatrixPair {
        zero: id.clone(),
        one: id,
    };
    let mut query = q_poly.to_vec();
    let mut i = 0;
    while i < r_vars {
        query.push(sum.clone());
        i += 1;
    }
    query.push(q_half.clone());
    Ok(query)
}

fn initial_spectrum<F: NTTField>(
    poly_size: usize,
    initial: &[F],
) -> Result<(Vec<F>, Vec<F>), Error> {
    ntt_table::<F>(poly_size)?;
    let native = F::get_ntt_table(poly_size.ilog2()).map_err(convert)?;
    let mut h0 = initial[..poly_size].to_vec();
    let mut h1 = initial[poly_size..2 * poly_size].to_vec();
    if h0.iter().any(|v| !v.is_zero()) {
        native.transform_slice(&mut h0);
    }
    if h1.iter().any(|v| !v.is_zero()) {
        native.transform_slice(&mut h1);
    }
    Ok((h0, h1))
}

fn evaluate_half<F: PrimeField>(
    width: usize,
    poly: Vec<F>,
    coefficients: &[MatrixPair<F>],
    rounds: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    let table = PackedTable::new(coefficients.len(), width, poly).map_err(convert)?;
    let mut row = crate::virtual_queries::evaluate(&table, coefficients).map_err(convert)?;
    let mut i = 0;
    while i < rounds.len() {
        row = rounds[i].combine(&row, &row).map_err(convert)?;
        i += 1;
    }
    Ok(row)
}

/// Evaluate the two halves of the round-constant initial NTT table.
pub fn eval_init_ntt_at_query<F: NTTField>(
    poly_size: usize,
    padded_rounds: usize,
    width: usize,
    initial: &[F],
    base_q: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    if initial.len() != 2 * poly_size {
        return Err(error("initial accumulator length mismatch"));
    }
    let c_vars = (poly_size / width).ilog2() as usize;
    let r_vars = padded_rounds.ilog2() as usize;
    if base_q.len() != c_vars + r_vars + 1 {
        return Err(error("eval_init_ntt_at_query variable count mismatch"));
    }
    let (h0, h1) = initial_spectrum(poly_size, initial)?;
    let coefficients = &base_q[..c_vars];
    let rounds = &base_q[c_vars..c_vars + r_vars];
    let v0 = evaluate_half(width, h0, coefficients, rounds)?;
    let v1 = evaluate_half(width, h1, coefficients, rounds)?;
    base_q[c_vars + r_vars].combine(&v0, &v1).map_err(convert)
}

fn concatenate<F: PrimeField>(
    width: usize,
    k_pad: usize,
    gate_vecs: &[Vec<F>],
) -> Result<Vec<F>, Error> {
    let mut flat = Vec::with_capacity(k_pad * width);
    let mut g = 0;
    while g < gate_vecs.len() {
        if gate_vecs[g].len() != width {
            return Err(error("gate vector width mismatch"));
        }
        flat.extend_from_slice(&gate_vecs[g]);
        g += 1;
    }
    Ok(flat)
}

/// Fold the gate axis, padding the high slots with zero.
pub fn fold_gate_vectors_with_pairs<F: PrimeField>(
    width: usize,
    gate_vecs: &[Vec<F>],
    gate_q: &[MatrixPair<F>],
) -> Result<Vec<F>, Error> {
    if gate_q.len() >= usize::BITS as usize {
        return Err(error("gate dimension overflow"));
    }
    let k_pad = 1usize << gate_q.len();
    if gate_vecs.is_empty() || gate_vecs.len() > k_pad {
        return Err(error("gate vector count exceeds gate_q dimension"));
    }
    if gate_q.is_empty() {
        return Ok(gate_vecs[0].clone());
    }
    let mut flat = concatenate(width, k_pad, gate_vecs)?;
    while flat.len() < k_pad * width {
        flat.push(F::zero());
    }
    let table = PackedTable::new(gate_q.len(), width, flat).map_err(convert)?;
    crate::virtual_queries::evaluate(&table, gate_q).map_err(convert)
}

fn with_prior<F: PrimeField>(width: usize, mut initial: Vec<F>, terms: &[Vec<F>]) -> Vec<F> {
    let mut j = 0;
    while j < terms.len() {
        let mut i = 0;
        while i < width {
            initial[i] += terms[j][i];
            i += 1;
        }
        j += 1;
    }
    initial
}

pub(super) type Queries<F> = (
    Vec<Vec<MatrixPair<F>>>,
    Vec<MatrixPair<F>>,
    Vec<MatrixPair<F>>,
);

#[allow(clippy::too_many_arguments)]
fn gate_values<F: NTTField>(
    width: usize,
    plan: &Plan,
    initial: &[F],
    query: &[MatrixPair<F>],
    radix: F,
    earlier: &[Vec<F>],
    left: &[Vec<F>],
    right: &[Vec<F>],
) -> Result<(Vec<F>, Vec<F>, Vec<F>), Error> {
    let base = eval_init_ntt_at_query(
        plan.polynomial_size,
        plan.padded_rounds,
        width,
        initial,
        query,
    )?;
    let first = with_prior(width, base, earlier);
    let second = plan.evaluate_delta(width, query)?;
    let target =
        reconstruct_virtual_monomial_terminal(width, radix, &vec![F::zero(); width], left, right);
    Ok((first, second, target))
}

#[allow(clippy::too_many_arguments)]
fn group_values<F, H, P, A>(
    plans: &[Plan],
    initials: &[A],
    pp: &P,
    radix: F,
    base: &[MatrixPair<F>],
    proof: &FusedPrefixMonomialProof<F>,
    num_gates: usize,
) -> Result<(Vec<Vec<F>>, Vec<Vec<F>>, Vec<Vec<F>>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    A: AsRef<[F]>,
{
    let width = pp.width();
    let mut ac0 = Vec::with_capacity(num_gates);
    let mut deltas = Vec::with_capacity(num_gates);
    let mut targets = Vec::with_capacity(num_gates);
    let mut i = 0;
    while i < num_gates {
        let (a, b, c) = gate_values(
            width,
            &plans[i],
            initials[i].as_ref(),
            base,
            radix,
            &proof.co2d_gt_ntt_values[i],
            &proof.digit_a_ntt_values[i],
            &proof.digit_b_ntt_values[i],
        )?;
        ac0.push(pp.normalize_values(a));
        deltas.push(pp.normalize_values(b));
        targets.push(pp.normalize_values(c));
        i += 1;
    }
    Ok((ac0, deltas, targets))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn terminal<F, H, P, A>(
    plans: &[Plan],
    initials: &[A],
    pp: &P,
    radix: F,
    query: &[MatrixPair<F>],
    proof: &FusedPrefixMonomialProof<F>,
    num_gates: usize,
) -> Result<(Vec<Vec<F>>, Queries<F>), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
    A: AsRef<[F]>,
{
    let width = pp.width();
    let dim = pp.num_vars();
    let base = &query[..dim];
    let gates = &query[dim..];
    let gt = prefix_gt_round_queries(
        plans[0].polynomial_size,
        plans[0].padded_rounds,
        width,
        base,
    )?;
    let (q0, q1) = project_half_queries(width, base)?;
    let (ac0, deltas, targets) =
        group_values::<F, H, P, A>(plans, initials, pp, radix, base, proof, num_gates)?;
    let x = fold_gate_vectors_with_pairs(width, &ac0, gates)?;
    let y = fold_gate_vectors_with_pairs(width, &deltas, gates)?;
    let z = fold_gate_vectors_with_pairs(width, &targets, gates)?;
    let mut values = Vec::with_capacity(3);
    values.push(pp.normalize_values(x));
    values.push(pp.normalize_values(y));
    values.push(pp.normalize_values(z));
    Ok((values, (gt, q0, q1)))
}
