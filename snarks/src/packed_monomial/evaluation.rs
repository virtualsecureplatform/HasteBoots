//! Evaluate the two public monomial tables in native bit-reversed order.
use super::*;
use algebra::matrix_weighted::ShapeError;

// The ordered 1024-point Goldilocks transform is part of the public
// statement. Use the root of the actual plan and reject any disagreement
// with the protocol constant before using it on this path.
fn public_root<F: NTTField>(size: usize) -> Result<F, Error> {
    let root = ntt_table::<F>(size)?.root();
    let modulus: u128 = F::MODULUS_VALUE.as_into();
    let value: u128 = root.value().as_into();
    if size == 1024 && modulus == 18446744069414584321 && value != 455906449640507599 {
        return Err(error("unexpected Goldilocks monomial root"));
    }
    Ok(root)
}

fn exponent(mut size: usize, mut lane: usize) -> usize {
    let mut reversed = 0;
    while size > 1 {
        reversed = 2 * reversed + (lane & 1);
        lane >>= 1;
        size >>= 1;
    }
    2 * reversed + 1
}

fn base<F: PrimeField>(size: usize, width: usize, phase: F) -> Vec<F> {
    let mut initial = Vec::with_capacity(width);
    let mut lane = 0;
    while lane < width {
        initial.push(power(phase, exponent(size, lane)));
        lane += 1;
    }
    initial
}

fn mix<F: PrimeField>(multiplier: F, left: &[F], right: &[F]) -> Vec<F> {
    let mut next = Vec::with_capacity(left.len());
    let mut i = 0;
    while i < left.len() {
        next.push(left[i] + multiplier * right[i]);
        i += 1;
    }
    next
}

fn fold_phase<F: PrimeField>(
    mut stride: usize,
    phase: F,
    query: &[MatrixPair<F>],
    mut row: Vec<F>,
) -> Result<Vec<F>, ShapeError> {
    let mut i = 0;
    while i < query.len() {
        let pair = &query[i];
        let left = pair.zero.mul_vector(&row)?;
        let right = pair.one.mul_vector(&row)?;
        row = mix(power(phase, stride), &left, &right);
        stride >>= 1;
        i += 1;
    }
    Ok(row)
}

fn fold_one<F: PrimeField>(width: usize, query: &[MatrixPair<F>]) -> Result<Vec<F>, ShapeError> {
    let mut row = vec![F::one(); width];
    let mut i = 0;
    while i < query.len() {
        row = query[i].combine(&row, &row)?;
        i += 1;
    }
    Ok(row)
}

fn subtract<F: PrimeField>(values: &[F], other: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(values.len());
    let mut i = 0;
    while i < values.len() {
        out.push(values[i] - other[i]);
        i += 1;
    }
    out
}

fn active_row<F: PrimeField>(
    size: usize,
    width: usize,
    root: F,
    rotation: usize,
    query: &[MatrixPair<F>],
    unit: &Option<Vec<F>>,
) -> Result<Vec<F>, ShapeError> {
    if rotation == 0 && unit.is_some() {
        return Ok(vec![F::zero(); width]);
    }
    let phase = power(root, rotation);
    let start = base(size, width, phase);
    let row = fold_phase(size / width, phase, query, start)?;
    match unit {
        Some(one) => Ok(subtract(&row, one)),
        None => Ok(row),
    }
}

fn rows<F: PrimeField>(
    plan: &Plan,
    width: usize,
    root: F,
    query: &[MatrixPair<F>],
    delta: bool,
) -> Result<Vec<F>, ShapeError> {
    let unit = if delta {
        Some(fold_one(width, query)?)
    } else {
        None
    };
    let mut cells = Vec::with_capacity(plan.padded_rounds * width);
    let mut i = 0;
    while i < plan.padded_rounds {
        let row = if i < plan.rotations.len() {
            active_row(
                plan.polynomial_size,
                width,
                root,
                plan.rotations[i],
                query,
                &unit,
            )?
        } else {
            vec![F::zero(); width]
        };
        cells.extend_from_slice(&row);
        i += 1;
    }
    Ok(cells)
}

fn folded<F: PrimeField>(
    plan: &Plan,
    width: usize,
    root: F,
    query: &[MatrixPair<F>],
    delta: bool,
) -> Result<Vec<F>, ShapeError> {
    let c = (plan.polynomial_size / width).ilog2() as usize;
    let r = plan.padded_rounds.ilog2() as usize;
    let values = rows(plan, width, root, &query[..c], delta)?;
    let table = PackedTable::new(r, width, values)?;
    let v = crate::virtual_queries::evaluate(&table, &query[c..c + r])?;
    query[c + r].combine(&v, &v)
}

pub(super) fn public_value<F: NTTField>(
    plan: &Plan,
    width: usize,
    query: &[MatrixPair<F>],
    delta: bool,
) -> Result<Vec<F>, Error> {
    if query.len() != plan.variables(width)? {
        return Err(error("public monomial query variable count"));
    }
    for pair in query {
        pair.validate(width).map_err(convert)?;
    }
    let root = public_root::<F>(plan.polynomial_size)?;
    folded(plan, width, root, query, delta).map_err(convert)
}
