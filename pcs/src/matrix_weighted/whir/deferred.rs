//! Inputs of the deferred verifier in transcript order. The registration
//! and opening code use the same immutable vectors, including repeated
//! queries and tables borrowed by several stages.

use super::{
    Commitment, DeferredStageClaim, Error, Field, LiftRowLayout, MatrixPair, PackedTable,
    Serialize, Transcript, canonical_entries, whir,
};
use algebra::PrimeField;
use helper::FiatShamirTranscript;

pub(super) fn commitments<D: Copy>(roots: &[&Commitment<D>]) -> (Vec<D>, Vec<whir::Commitment<D>>) {
    let mut digests = Vec::with_capacity(roots.len());
    let mut inputs = Vec::with_capacity(roots.len());
    let mut i = 0;
    while i < roots.len() {
        let root = roots[i].root;
        digests.push(root);
        inputs.push(whir::Commitment { root });
        i += 1;
    }
    (digests, inputs)
}

pub(super) fn index_sets<F: PrimeField>(stages: &[DeferredStageClaim<F>]) -> Vec<&[usize]> {
    stages.iter().map(|s| s.table_indices.as_slice()).collect()
}

fn selected_values<F: Field>(
    values: &[Vec<F>],
    count: usize,
    width: usize,
) -> Result<Vec<Vec<F>>, Error> {
    if values.len() != count {
        return Err(Error("ordered query count"));
    }
    let mut out = Vec::with_capacity(count);
    let mut q = 0;
    while q < count {
        if values[q].len() != width {
            return Err(Error("ordered query shape"));
        }
        out.push(canonical_entries(&values[q]));
        q += 1;
    }
    Ok(out)
}

fn registered_stage<F: PrimeField>(
    stage: &DeferredStageClaim<F>,
    count: usize,
    width: usize,
) -> Result<Vec<Vec<Vec<F>>>, Error> {
    let n = stage.table_indices.len();
    if n == 0 || stage.queries.is_empty() || stage.values_per_table.len() != n {
        return Err(Error("deferred stage shape mismatch"));
    }
    let mut out = Vec::with_capacity(n);
    let mut pos = 0;
    while pos < n {
        out.push(selected_values(&stage.values_per_table[pos], count, width)?);
        pos += 1;
    }
    Ok(out)
}

pub(super) fn registered_values<F: PrimeField>(
    stages: &[DeferredStageClaim<F>],
    questions: &[Vec<Vec<MatrixPair<F>>>],
    width: usize,
) -> Result<Vec<Vec<Vec<Vec<F>>>>, Error> {
    let mut out = Vec::with_capacity(stages.len());
    let mut i = 0;
    while i < stages.len() {
        out.push(registered_stage(&stages[i], questions[i].len(), width)?);
        i += 1;
    }
    Ok(out)
}

// A three-level fold on eight lanes for the ordinary packed profile.
// The input matrices have already passed canonical_pair. Reading the two
// adjacent blocks together makes the low-bit-first ordering explicit.
fn top_component<F: Field>(left: &[F], right: &[F], src: &[F], base: usize, lane: usize) -> F {
    let mut acc = F::zero();
    let mut j = 0;
    while j < 8 {
        let a = left[lane * 8 + j] * src[base + j];
        let b = right[lane * 8 + j] * src[base + 8 + j];
        acc = acc + (a + b);
        j += 1;
    }
    acc
}

fn top_layer<F: Field>(pair: &MatrixPair<F>, src: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(src.len() / 2);
    let mut i = 0;
    while i < src.len() / 2 {
        out.push(top_component(
            pair.zero.values(),
            pair.one.values(),
            src,
            i / 8 * 16,
            i % 8,
        ));
        i += 1;
    }
    out
}

fn top_three<F: Field>(src: &[F], query: &[MatrixPair<F>]) -> Vec<F> {
    let first = top_layer(&query[0], src);
    let second = top_layer(&query[1], &first);
    top_layer(&query[2], &second)
}

fn agrees<F: Field>(lhs: &[F], rhs: &[F]) -> bool {
    if lhs.len() != rhs.len() {
        return false;
    }
    let mut i = 0;
    while i < lhs.len() {
        if lhs[i].canonicalized() != rhs[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn physical_claim<F: Field>(
    layout: &LiftRowLayout,
    raw: &[F],
    width: usize,
    high: usize,
    query: &[MatrixPair<F>],
    expected: &[F],
) -> Result<Vec<F>, Error> {
    if layout.phys_rows.checked_mul(width) != Some(raw.len()) {
        return Err(Error("deferred lift row_evals shape mismatch"));
    }
    let phys = canonical_entries(raw);
    let full = layout.expand_row_evals(&phys, width)?;
    let got = if width == 8 && high == 3 && full.len() == 64 && query.len() == 3 {
        top_three(&full, query)
    } else {
        PackedTable::evaluate_slice(high, width, &full, query)
            .map_err(|_| Error("deferred lift top evaluation"))?
    };
    if !agrees(&got, expected) {
        return Err(Error(
            "deferred LiftWHIR top-level matrix evaluation check failed",
        ));
    }
    Ok(phys)
}

fn physical_column<F: Field>(
    layout: &LiftRowLayout,
    rows: &[Vec<F>],
    width: usize,
    low: usize,
    high: usize,
    questions: &[Vec<MatrixPair<F>>],
    expected: &[Vec<F>],
) -> Result<Vec<Vec<F>>, Error> {
    if rows.len() != questions.len() {
        return Err(Error("deferred lift row_evals query count mismatch"));
    }
    let mut out = Vec::with_capacity(rows.len());
    let mut q = 0;
    while q < rows.len() {
        out.push(physical_claim(
            layout,
            &rows[q],
            width,
            high,
            &questions[q][low..],
            &expected[q],
        )?);
        q += 1;
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn physical_stage<F: Field>(
    layouts: &[LiftRowLayout],
    indices: &[usize],
    rows: &[Vec<Vec<F>>],
    width: usize,
    low: usize,
    high: usize,
    questions: &[Vec<MatrixPair<F>>],
    expected: &[Vec<Vec<F>>],
) -> Result<Vec<Vec<Vec<F>>>, Error> {
    if rows.len() != indices.len() {
        return Err(Error("deferred lift row_evals table count mismatch"));
    }
    let mut out = Vec::with_capacity(rows.len());
    let mut pos = 0;
    while pos < rows.len() {
        out.push(physical_column(
            &layouts[indices[pos]],
            &rows[pos],
            width,
            low,
            high,
            questions,
            &expected[pos],
        )?);
        pos += 1;
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn physical_rows<F: PrimeField>(
    stages: &[DeferredStageClaim<F>],
    layouts: &[LiftRowLayout],
    rows: &[Vec<Vec<Vec<F>>>],
    width: usize,
    low: usize,
    high: usize,
    questions: &[Vec<Vec<MatrixPair<F>>>],
    expected: &[Vec<Vec<Vec<F>>>],
) -> Result<Vec<Vec<Vec<Vec<F>>>>, Error> {
    if rows.len() != stages.len() {
        return Err(Error("deferred lift row_evals stage count mismatch"));
    }
    let mut out = Vec::with_capacity(rows.len());
    let mut s = 0;
    while s < rows.len() {
        out.push(physical_stage(
            layouts,
            &stages[s].table_indices,
            &rows[s],
            width,
            low,
            high,
            &questions[s],
            &expected[s],
        )?);
        s += 1;
    }
    Ok(out)
}

fn transforms<F: PrimeField>(stages: &[DeferredStageClaim<F>]) -> Option<Vec<Option<u64>>> {
    if stages.iter().any(|s| s.ntt_poly_size.is_some()) {
        Some(
            stages
                .iter()
                .map(|s| s.ntt_poly_size.map(|n| n as u64))
                .collect(),
        )
    } else {
        None
    }
}

pub(super) fn plain_gamma<F: PrimeField, E: Field + Serialize>(
    child: &mut Transcript<E>,
    stages: &[DeferredStageClaim<F>],
) -> E {
    if let Some(blocks) = transforms(stages) {
        child.append_message(b"WHIR deferred stage virtual NTT v1", &blocks);
    }
    child.get_challenge(b"WHIR deferred batch gamma v1")
}

pub(super) fn lift_gamma<F: PrimeField + Serialize, E: Field + Serialize>(
    child: &mut Transcript<E>,
    stages: &[DeferredStageClaim<F>],
    announce_layouts: bool,
    layouts: &[LiftRowLayout],
    rows: &[Vec<Vec<Vec<F>>>],
) -> E {
    if announce_layouts {
        child.append_message(b"LiftWHIR deferred row layouts v1", &layouts);
    }
    if let Some(blocks) = transforms(stages) {
        child.append_message(b"WHIR deferred stage virtual NTT v1", &blocks);
    }
    child.append_message(b"LiftWHIR deferred row evals v1", &rows);
    child.get_challenge(b"WHIR deferred batch gamma v1")
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks as F, matrix_weighted::Matrix};

    fn question(seed: u64) -> Vec<MatrixPair<F>> {
        (0..3)
            .map(|j| {
                let matrix = |v: u64| {
                    let words = (0..64)
                        .map(|i| {
                            let x: u64 = seed * 31 + j * 100 + i * i * 7 + v;
                            F::new(x.wrapping_mul(0x739b_f3d9_86d7_210b))
                        })
                        .collect();
                    Matrix::new(8, words).unwrap()
                };
                MatrixPair {
                    zero: matrix(0),
                    one: matrix(139),
                }
            })
            .collect()
    }

    #[test]
    fn packed_top_matches_reference_and_rejects_wrong_answers() {
        let (full, half) = LiftRowLayout::pbs_padded_pair(728, 8);
        for layout in [full, half, LiftRowLayout::dense(8)] {
            for seed in 0..80 {
                let query = question(seed);
                let raw = (0..layout.phys_rows * 8)
                    .map(|i| {
                        let j = if seed % 5 == 0 { i % 8 } else { i };
                        F::new(((j as u64 + 1) * seed).wrapping_mul(0x4035_9315_224c_8211))
                    })
                    .collect::<Vec<_>>();
                let input = layout.expand_row_evals(&raw, 8).unwrap();
                let want = PackedTable::evaluate_slice(3, 8, &input, &query).unwrap();
                assert_eq!(top_three(&input, &query), want);
                let mut claim = canonical_entries(&want);
                let got = physical_claim(&layout, &raw, 8, 3, &query, &claim).unwrap();
                assert_eq!(got, canonical_entries(&raw));
                claim[seed as usize % 8] += F::new(1u64);
                assert!(physical_claim(&layout, &raw, 8, 3, &query, &claim).is_err());
                assert!(physical_claim(&layout, &raw[1..], 8, 3, &query, &claim).is_err());
            }
        }
    }

    #[test]
    fn registration_checks_each_nested_length_and_preserves_order() {
        let query = question(3);
        let qs = vec![query.clone(), query];
        let a = vec![F::new(29u64); 8];
        let b = vec![F::new(5u64); 8];
        let values = vec![vec![a.clone(), b.clone()], vec![b, a]];
        let mut stage = DeferredStageClaim {
            table_indices: vec![4, 1],
            queries: qs.clone(),
            values_per_table: values.clone(),
            ntt_poly_size: Some(1024),
        };
        let read = |s: &DeferredStageClaim<F>| {
            registered_values(std::slice::from_ref(s), std::slice::from_ref(&qs), 8)
        };
        assert_eq!(read(&stage).unwrap(), vec![values]);
        stage.values_per_table[1][1].pop();
        assert!(read(&stage).is_err());
        stage.values_per_table[1].pop();
        assert!(read(&stage).is_err());
        stage.values_per_table.pop();
        assert!(read(&stage).is_err());
    }
}
