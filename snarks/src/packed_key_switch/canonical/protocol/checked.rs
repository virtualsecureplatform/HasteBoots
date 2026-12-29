//! Public endpoint checks shared by the two deferred key-switch verifiers.
//! These operate on small tables only. A gate consumes its own point,
//! accumulator and proof rows. All arrays are in Boolean-index-major order.
use super::*;
use crate::virtual_queries::evaluate;
use algebra::matrix_weighted::MatrixPair;

type Endpoint<F> = (Vec<F>, Vec<F>, F, PackedTable<F>);
type Batch<F> = (Vec<Vec<F>>, Vec<Vec<F>>, Vec<F>, Vec<PackedTable<F>>);

pub(super) fn endpoint<F, H, P>(
    pp: &Parameters<'_, P>,
    cfg: &Config,
    acc: &[F],
    a: &[F],
    b: F,
) -> Result<Endpoint<F>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let acc = pp.coefficients.normalize_values(acc.to_vec());
    let a = pp.coefficients.normalize_values(a.to_vec());
    let b = pp.coefficients.normalize_values(vec![b])[0];
    let input = input_dimensions(pp.input.num_vars(), pp.input.width(), cfg, &acc)?;
    Ok((acc, a, b, input))
}

pub(super) fn batch<F, H, P>(
    pp: &Parameters<'_, P>,
    cfg: &Config,
    accs: &[&[F]],
    masks: &[&[F]],
    bodies: &[F],
) -> Result<Batch<F>, Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let mut norm_accs = Vec::with_capacity(accs.len());
    let mut norm_as = Vec::with_capacity(accs.len());
    let mut norm_bs = Vec::with_capacity(accs.len());
    let mut inputs = Vec::with_capacity(accs.len());
    let mut i = 0;
    while i < accs.len() {
        let (acc, a, b, input) = endpoint::<F, H, P>(pp, cfg, accs[i], masks[i], bodies[i])?;
        norm_accs.push(acc);
        norm_as.push(a);
        norm_bs.push(b);
        inputs.push(input);
        i += 1;
    }
    Ok((norm_accs, norm_as, norm_bs, inputs))
}

fn radix<F: Field>(bits: u32) -> F {
    let mut base = F::one();
    let mut i = 0;
    while i < bits {
        base = base + base;
        i += 1;
    }
    base
}

fn reconstructed<F: Field>(base: F, rows: &[Vec<F>], lane: usize) -> F {
    let mut result = F::zero();
    let mut power = F::one();
    let mut i = 0;
    while i < rows.len() {
        result = result + power * rows[i][lane];
        power = power * base;
        i += 1;
    }
    result
}

fn reconstruction<F: Field>(width: usize, bits: u32, rows: &[Vec<F>]) -> Vec<F> {
    let base = radix::<F>(bits);
    let mut out = Vec::with_capacity(width);
    let mut i = 0;
    while i < width {
        out.push(reconstructed(base, rows, i));
        i += 1;
    }
    out
}

fn equal<F: Field>(lhs: &[F], rhs: &[F]) -> bool {
    if lhs.len() != rhs.len() {
        return false;
    }
    let mut i = 0;
    while i < lhs.len() {
        if lhs[i] != rhs[i] {
            return false;
        }
        i += 1;
    }
    true
}

// Callers validate every digit vector before invoking the reconstruction.
pub(super) fn known<F, H, P>(
    pp: &P,
    bits: u32,
    input: &PackedTable<F>,
    query: &[MatrixPair<F>],
    rows: &[Vec<F>],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if bits == 0 || bits >= usize::BITS || rows.iter().any(|v| v.len() != input.width()) {
        return Err(error("virtual key-switch digit shape"));
    }
    let iv = pp.normalize_values(evaluate(input, query).map_err(convert)?);
    let recon = pp.normalize_values(reconstruction(input.width(), bits, rows));
    if !equal(&recon, &iv) {
        return Err(error(
            "virtual key-switch radix reconstruction mismatch against final_accumulator",
        ));
    }
    Ok(())
}

pub(super) fn all_known<F, H, P>(
    pp: &P,
    bits: u32,
    inputs: &[PackedTable<F>],
    queries: &[Vec<MatrixPair<F>>],
    rows: &[Vec<Vec<F>>],
) -> Result<(), Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    if rows.len() != queries.len() {
        return Err(error("virtual key-switch evaluation count"));
    }
    let mut i = 0;
    while i < queries.len() {
        known::<F, H, P>(pp, bits, &inputs[i], &queries[i], &rows[i])?;
        i += 1;
    }
    Ok(())
}

pub(super) fn factors<F: NTTField>(
    cfg: &Config,
    width: usize,
    vars: usize,
    acc: &[F],
    a: &[F],
    b: F,
    query: &[MatrixPair<F>],
    value: &[F],
) -> Result<Vec<Vec<F>>, Error> {
    let (mask, target) = extraction_tables_dimensions(vars, width, cfg, acc, a, b)?;
    let mut out = Vec::with_capacity(3);
    out.push(value.to_vec());
    out.push(evaluate(&mask, query).map_err(convert)?);
    out.push(evaluate(&target, query).map_err(convert)?);
    Ok(out)
}

#[cfg(test)]
mod tests;
