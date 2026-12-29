//! Registration order for the ordinary 728/1024 virtual PBS openings.
//!
//! The prover builds stages in several places. Check their shape together,
//! before a verifier commits to a particular ordering of columns and queries.
//! Return the very same borrows so the checked slices are the PCS inputs.
use crate::packed_oracle::CanonicalVerifierOracle;
use algebra::PrimeField;
use algebra::matrix_weighted::MatrixPair;
use pcs::matrix_weighted::Commitment;
use pcs::matrix_weighted::backend::{DeferredStageClaim, LiftRowLayout};

#[cfg(test)]
mod tests;

pub(crate) fn accumulator_slices<F>(accumulators: &[Vec<F>]) -> Vec<&[F]> {
    accumulators.iter().map(Vec::as_slice).collect()
}

// Move the per-gate stages around the three shared stages without
// changing the order of either group.
fn with_tail<F: PrimeField>(
    mut stages: Vec<DeferredStageClaim<F>>,
    tail: Vec<DeferredStageClaim<F>>,
) -> Vec<DeferredStageClaim<F>> {
    for claim in tail {
        stages.push(claim);
    }
    stages
}

// Copying only a prefix would let the encoded rows differ from the
// rows consumed by the PCS. Check the two gate dimensions together.
fn rectangular<T>(rows: &[Vec<T>], gates: usize, width: usize) -> bool {
    if rows.len() != gates {
        return false;
    }
    let mut i = 0;
    while i < gates {
        if rows[i].len() != width {
            return false;
        }
        i += 1;
    }
    true
}

fn coefficient_rows<F: PrimeField>(
    gates: usize,
    count: usize,
    rows: &[Vec<Vec<Vec<F>>>],
) -> Vec<Vec<Vec<F>>> {
    let mut values = Vec::with_capacity(gates * count);
    let mut g = 0;
    while g < gates {
        let mut j = 0;
        while j < count {
            values.push(rows[g][j].clone());
            j += 1;
        }
        g += 1;
    }
    values
}

pub(crate) fn singleton<T>(value: T) -> Vec<T> {
    let mut out = Vec::with_capacity(1);
    out.push(value);
    out
}

fn lookup_rows<F: PrimeField>(
    gates: usize,
    count: usize,
    rows: &[Vec<Vec<F>>],
) -> Vec<Vec<Vec<F>>> {
    // Within each gate the borrow values immediately follow the digits.
    // Only the commitment registry has a gap between these two groups.
    let mut values = Vec::with_capacity(gates * count);
    let mut g = 0;
    while g < gates {
        let mut j = 0;
        while j < count {
            values.push(singleton(rows[g][j].clone()));
            j += 1;
        }
        g += 1;
    }
    values
}

fn key_rows<F: PrimeField>(rows: &[Vec<Vec<F>>]) -> Vec<Vec<Vec<F>>> {
    let mut values = Vec::with_capacity(rows.len());
    let mut j = 0;
    while j < rows.len() {
        values.push(rows[j].clone());
        j += 1;
    }
    values
}

/// The two product stages and the terminal GKR stage of both batched
/// roles. The switching role has one input stage per gate before these.
/// All indices are in the registry of gate witnesses followed by keys.
#[allow(clippy::too_many_arguments)]
pub(crate) fn assemble<F: PrimeField>(
    gates: usize,
    switching: bool,
    digits: usize,
    first_borrow: usize,
    borrows: usize,
    n: usize,
    product: Vec<Vec<MatrixPair<F>>>,
    coefficients: &[Vec<Vec<Vec<F>>>],
    keys: &[Vec<Vec<F>>],
    lookup: Vec<MatrixPair<F>>,
    evaluations: &[Vec<Vec<F>>],
    mut inputs: Vec<DeferredStageClaim<F>>,
    tail: Vec<DeferredStageClaim<F>>,
) -> Result<Vec<DeferredStageClaim<F>>, ()> {
    let lead = if switching { gates } else { 0 };
    if inputs.len() != lead {
        return Err(());
    }
    if keys.len() != digits {
        return Err(());
    }
    if !rectangular(coefficients, gates, digits + 1) {
        return Err(());
    }
    if !rectangular(evaluations, gates, digits + borrows) {
        return Err(());
    }
    let stride = first_borrow + borrows;
    inputs.push(DeferredStageClaim {
        table_indices: grouped(gates, stride, 0, digits + 1),
        queries: product.clone(),
        values_per_table: coefficient_rows(gates, digits + 1, coefficients),
        ntt_poly_size: Some(n),
    });
    inputs.push(DeferredStageClaim {
        table_indices: block(gates * stride, digits),
        queries: product,
        values_per_table: key_rows(keys),
        ntt_poly_size: None,
    });
    inputs.push(DeferredStageClaim {
        table_indices: sources(gates, stride, digits, first_borrow, borrows),
        queries: singleton(lookup),
        values_per_table: lookup_rows(gates, digits + borrows, evaluations),
        ntt_poly_size: None,
    });
    Ok(with_tail(inputs, tail))
}

pub(crate) enum ClaimError {
    Factors,
    Source,
}

pub(crate) fn block_claim<F: PrimeField>(
    start: usize,
    len: usize,
    claims: (Vec<Vec<MatrixPair<F>>>, Vec<Vec<Vec<F>>>),
    ntt_poly_size: Option<usize>,
) -> DeferredStageClaim<F> {
    let (queries, values_per_table) = claims;
    DeferredStageClaim {
        table_indices: block(start, len),
        queries,
        values_per_table,
        ntt_poly_size,
    }
}

// Direct proofs register only the first occurrence of an equal source.
// The digit tables start the registry. The borrow tables follow the key.
fn direct_indices(
    digits: usize,
    borrows: usize,
    offset: usize,
    reps: &[usize],
) -> Result<Vec<usize>, ClaimError> {
    let mut indices = Vec::with_capacity(reps.len());
    let mut j = 0;
    while j < reps.len() {
        let i = reps[j];
        if i < digits {
            indices.push(i);
        } else {
            let borrow = i - digits;
            if borrow >= borrows {
                return Err(ClaimError::Source);
            }
            indices.push(offset + borrow);
        }
        j += 1;
    }
    Ok(indices)
}

fn factors<F: PrimeField>(
    digits: usize,
    values: &[Vec<Vec<F>>],
    column: usize,
) -> Vec<Vec<Vec<F>>> {
    let mut out = Vec::with_capacity(digits + 1);
    let mut j = 0;
    while j < digits {
        out.push(values[2 * j + column].clone());
        j += 1;
    }
    if column == 0 {
        out.push(values[2 * digits].clone());
    }
    out
}

/// Insert the three shared stages at the same position for the direct
/// and batched proof formats. Direct product factors alternate coefficient
/// and key rows, followed by the output row.
pub(crate) fn direct_stages<F: PrimeField>(
    digits: usize,
    key_offset: usize,
    poly_size: usize,
    borrows: usize,
    products: crate::packed_relation::DeferredClaims<F>,
    lookup: crate::packed_extension_lookup::canonical::gkr::DeferredClaims<F>,
    mut stages: Vec<DeferredStageClaim<F>>,
) -> Result<Vec<DeferredStageClaim<F>>, ClaimError> {
    let (queries, values) = products;
    if values.len() != 2 * digits + 1 {
        return Err(ClaimError::Factors);
    }
    let (reps, points, rows) = lookup;
    let indices = direct_indices(digits, borrows, key_offset + digits, &reps)?;
    let coefficients = factors(digits, &values, 0);
    let keys = factors(digits, &values, 1);
    stages.push(block_claim(
        0,
        digits + 1,
        (queries.clone(), coefficients),
        Some(poly_size),
    ));
    stages.push(block_claim(key_offset, digits, (queries, keys), None));
    stages.push(DeferredStageClaim {
        table_indices: indices,
        queries: points,
        values_per_table: rows,
        ntt_poly_size: None,
    });
    Ok(stages)
}

pub(crate) fn individual<F: PrimeField>(rows: Vec<Vec<F>>) -> Vec<Vec<Vec<F>>> {
    let mut answers = Vec::with_capacity(rows.len());
    for row in rows {
        answers.push(singleton(row));
    }
    answers
}

// A commitment can occur in several columns. Preserve each occurrence
// here, including key entries repeated in the witness segment.
fn append_roots<'a, D>(
    mut roots: Vec<&'a Commitment<D>>,
    group: &'a [Commitment<D>],
) -> Vec<&'a Commitment<D>> {
    let mut i = 0;
    while i < group.len() {
        roots.push(&group[i]);
        i += 1;
    }
    roots
}

fn append_keys<'a, D, P>(
    mut roots: Vec<&'a Commitment<D>>,
    keys: &[CanonicalVerifierOracle<'a, D, P>],
) -> Vec<&'a Commitment<D>> {
    let mut i = 0;
    while i < keys.len() {
        roots.push(keys[i].commitment);
        i += 1;
    }
    roots
}

pub(crate) fn direct_roots<'a, D, P>(
    coefficients: &'a [Commitment<D>],
    accumulator: Option<&'a Commitment<D>>,
    keys: &[CanonicalVerifierOracle<'a, D, P>],
    borrows: &'a [Commitment<D>],
) -> Vec<&'a Commitment<D>> {
    let capacity = coefficients.len() + 1 + keys.len() + borrows.len();
    let mut roots = append_roots(Vec::with_capacity(capacity), coefficients);
    if let Some(input) = accumulator {
        roots.push(input);
    }
    let roots = append_keys(roots, keys);
    append_roots(roots, borrows)
}

pub(crate) fn batch_roots<'a, D, P>(
    gates: usize,
    stride: usize,
    coefficients: &'a [Vec<Commitment<D>>],
    accumulators: Option<&'a [Commitment<D>]>,
    borrows: &'a [Vec<Commitment<D>>],
    keys: &[CanonicalVerifierOracle<'a, D, P>],
) -> Result<Vec<&'a Commitment<D>>, ()> {
    // Check each boundary before concatenation. A correct total length alone
    // cannot distinguish a missing root from an extra root at the next gate.
    if gates == 0 || !rectangular(coefficients, gates, keys.len() + 1) || borrows.is_empty() {
        return Err(());
    }
    if !rectangular(borrows, gates, borrows[0].len()) {
        return Err(());
    }
    if let Some(inputs) = accumulators {
        if inputs.len() != gates {
            return Err(());
        }
    }
    Ok(collect_batch(gates, stride, coefficients, accumulators, borrows, keys))
}

fn collect_batch<'a, D, P>(
    gates: usize,
    stride: usize,
    coefficients: &'a [Vec<Commitment<D>>],
    accumulators: Option<&'a [Commitment<D>]>,
    borrows: &'a [Vec<Commitment<D>>],
    keys: &[CanonicalVerifierOracle<'a, D, P>],
) -> Vec<&'a Commitment<D>> {
    let mut roots = Vec::with_capacity(gates * stride + keys.len());
    let mut g = 0;
    while g < gates {
        roots = append_roots(roots, &coefficients[g]);
        if let Some(inputs) = accumulators {
            roots.push(&inputs[g]);
        }
        roots = append_roots(roots, &borrows[g]);
        g += 1;
    }
    append_keys(roots, keys)
}

type Check = Result<(), ()>;

fn extend_block(mut indices: Vec<usize>, start: usize, len: usize) -> Vec<usize> {
    let mut i = 0;
    while i < len {
        indices.push(start + i);
        i += 1;
    }
    indices
}

fn block(start: usize, len: usize) -> Vec<usize> {
    extend_block(Vec::new(), start, len)
}

fn grouped(gates: usize, stride: usize, start: usize, len: usize) -> Vec<usize> {
    let mut indices = Vec::new();
    let mut g = 0;
    while g < gates {
        indices = extend_block(indices, stride * g + start, len);
        g += 1;
    }
    indices
}

fn sources(gates: usize, stride: usize, digits: usize, first: usize, extra: usize) -> Vec<usize> {
    let mut indices = Vec::new();
    let mut g = 0;
    while g < gates {
        indices = extend_block(indices, stride * g, digits);
        indices = extend_block(indices, stride * g + first, extra);
        g += 1;
    }
    indices
}

// Only the direct single-gate verifier coalesces repeated lookup sources.
// Those sources have one logical context and occur in increasing table order.
fn earlier<D: PartialEq>(roots: &[&Commitment<D>], indices: &[usize], i: usize) -> bool {
    let mut j = 0;
    while j < indices.len() {
        let slot = indices[j];
        if slot < i && roots[slot].root == roots[i].root {
            return true;
        }
        j += 1;
    }
    false
}

fn selected<D: PartialEq>(
    roots: &[&Commitment<D>],
    indices: Vec<usize>,
    direct: bool,
) -> Vec<usize> {
    if !direct {
        return indices;
    }
    let mut out = Vec::new();
    let mut j = 0;
    while j < indices.len() {
        let slot = indices[j];
        if !earlier(roots, &indices, slot) {
            out.push(slot);
        }
        j += 1;
    }
    out
}

fn request<F: PrimeField>(
    s: &DeferredStageClaim<F>,
    tables: Vec<usize>,
    count: usize,
    transformed: bool,
) -> Check {
    if s.table_indices.len() != tables.len() || s.queries.len() != count {
        return Err(());
    }
    match s.ntt_poly_size {
        Some(n) => {
            if !transformed || n != 1024 {
                return Err(());
            }
        }
        None => {
            if transformed {
                return Err(());
            }
        }
    }
    let mut j = 0;
    while j < tables.len() {
        if s.table_indices[j] != tables[j] {
            return Err(());
        }
        j += 1;
    }
    Ok(())
}

fn shared(gates: usize) -> usize {
    if gates == 1 { 1 } else { 6 }
}

fn valid_row(dup: bool, i: usize, slot: Option<usize>) -> bool {
    match slot {
        None => i == 3 || i == 7,
        Some(x) => {
            if i == 3 || i == 7 {
                false
            } else if i < 4 {
                x == i
            } else if dup {
                x == i - 4
            } else {
                x == i - 1
            }
        }
    }
}

fn row(layout: &LiftRowLayout, dup: bool) -> Check {
    if layout.phys_rows != (if dup { 3 } else { 6 }) || layout.row_map.len() != 8 {
        return Err(());
    }
    let mut i = 0;
    while i < 8 {
        if !valid_row(dup, i, layout.row_map[i]) {
            return Err(());
        }
        i += 1;
    }
    Ok(())
}

fn layout_order(layouts: &[LiftRowLayout], gates: usize, stride: usize, direct: bool) -> Check {
    let mut i = 0;
    while i < layouts.len() {
        let dup = if direct {
            i < 16 || i >= 34
        } else {
            i < stride * gates && (i % stride < 16 || i % stride >= stride - 2)
        };
        row(&layouts[i], dup)?;
        i += 1;
    }
    Ok(())
}

fn prefix_stages<F: PrimeField>(s: &[DeferredStageClaim<F>], k: usize) -> Check {
    if s.len() != 7 {
        return Err(());
    }
    request(&s[3], grouped(k, 19, 16, 1), 10, true)?;
    request(&s[4], grouped(k, 19, 0, 8), 1, true)?;
    request(&s[5], grouped(k, 19, 8, 8), 1, true)?;
    request(&s[6], grouped(k, 19, 16, 1), 1, false)
}

fn fused_gate<F: PrimeField>(s: &[DeferredStageClaim<F>], g: usize) -> Check {
    let base = 20 * g;
    let j = 3 + 5 * g;
    request(&s[j], block(base + 17, 1), 14, false)?;
    request(&s[j + 1], block(base + 16, 1), 2, false)?;
    request(&s[j + 2], block(base + 17, 1), 1, true)?;
    request(&s[j + 3], block(base, 8), 1, true)?;
    request(&s[j + 4], block(base + 8, 8), 1, true)
}

fn fused<F: PrimeField>(s: &[DeferredStageClaim<F>], k: usize) -> Check {
    if s.len() != 3 + 5 * k {
        return Err(());
    }
    let mut g = 0;
    while g < k {
        fused_gate(s, g)?;
        g += 1;
    }
    Ok(())
}

fn rotation<F: PrimeField, D: PartialEq>(
    roots: &[&Commitment<D>],
    s: &[DeferredStageClaim<F>],
    layouts: &[LiftRowLayout],
    k: usize,
    direct: bool,
    prefixed: bool,
) -> Check {
    let stride = if prefixed { 19 } else { 20 };
    if roots.len() != stride * k + 16 || layouts.len() != roots.len() || s.len() < 3 {
        return Err(());
    }
    layout_order(layouts, k, stride, direct)?;
    let first = if direct { 34 } else { stride - 2 };
    let key = if direct { 18 } else { stride * k };
    request(&s[0], grouped(k, stride, 0, 17), shared(k), true)?;
    request(&s[1], block(key, 16), shared(k), false)?;
    let candidates = sources(k, stride, 16, first, 2);
    request(&s[2], selected(roots, candidates, direct), 1, false)?;
    if prefixed {
        prefix_stages(s, k)
    } else {
        fused(s, k)
    }
}

fn switching_gates<F: PrimeField>(s: &[DeferredStageClaim<F>], k: usize) -> Check {
    let mut g = 0;
    while g < k {
        request(&s[g], block(26 * g, 13), 1, false)?;
        request(&s[k + 3 + g], block(26 * g + 13, 1), 1, false)?;
        g += 1;
    }
    Ok(())
}

fn switching<F: PrimeField, D: PartialEq>(
    roots: &[&Commitment<D>],
    s: &[DeferredStageClaim<F>],
    k: usize,
    direct: bool,
) -> Check {
    if roots.len() != 26 * k + 13 || s.len() != 2 * k + 3 {
        return Err(());
    }
    let first = if direct { 27 } else { 14 };
    let key = if direct { 14 } else { 26 * k };
    request(&s[k], grouped(k, 26, 0, 14), shared(k), true)?;
    request(&s[k + 1], block(key, 13), shared(k), false)?;
    let candidates = sources(k, 26, 13, first, 12);
    request(&s[k + 2], selected(roots, candidates, direct), 1, false)?;
    switching_gates(s, k)
}

type Opening<'a, F, D> = (
    &'a [&'a Commitment<D>],
    &'a [DeferredStageClaim<F>],
    &'a [LiftRowLayout],
);

#[allow(clippy::too_many_arguments)]
pub(crate) fn checked<'a, F: PrimeField, D: PartialEq>(
    n: usize,
    lwe: usize,
    digits: usize,
    degree: usize,
    gates: usize,
    lifted: bool,
    direct: bool,
    prefixed: bool,
    rows: usize,
    roots: &'a [&'a Commitment<D>],
    stages: &'a [DeferredStageClaim<F>],
    layouts: &'a [LiftRowLayout],
) -> Result<Opening<'a, F, D>, ()> {
    if n == 1024 && lwe == 728 && degree == 6 && gates <= 1024 {
        if lifted {
            if digits == 8 && rows == 8 {
                rotation(roots, stages, layouts, gates, direct, prefixed)?;
            }
        } else if digits == 13 {
            switching(roots, stages, gates, direct)?;
        }
    }
    Ok((roots, stages, layouts))
}
