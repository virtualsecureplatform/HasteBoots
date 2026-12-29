//! Ordered verifier queries shared by the classical virtual protocols.
use algebra::{
    Field, PrimeField,
    matrix_weighted::{MatrixPair, PackedTable, ShapeError},
};
use helper::{FiatShamirTranscript, Transcript};
use sumcheck::packed::challenge_pair;

/// Smallest power of two covering the public rows. A failed doubling
/// rejects the same overflow as checked_next_power_of_two.
pub(crate) fn padded_rows(count: usize) -> Option<usize> {
    let mut capacity = 1usize;
    while capacity < count {
        match capacity.checked_mul(2) {
            Some(next) => capacity = next,
            None => return None,
        }
    }
    Some(capacity)
}

/// One independent width-element challenge per variable, in wire order.
pub(crate) fn point<F: PrimeField>(
    trans: &mut Transcript<F>,
    vars: usize,
    width: usize,
    label: &'static [u8],
) -> Result<Vec<MatrixPair<F>>, ShapeError> {
    let mut pairs = Vec::with_capacity(vars);
    let mut i = 0;
    while i < vars {
        let coins = trans.get_vec_challenge(label, width);
        pairs.push(challenge_pair(&coins)?);
        i += 1;
    }
    Ok(pairs)
}

/// Return callbacks' successful outputs in gate order. The caller can then
/// build the opening stages without a second mutable vector in the closure.
pub(crate) fn visit_gates<A, B, E, R, Callback>(
    count: usize,
    parameters: &A,
    inputs: &B,
    visit: &mut Callback,
) -> Result<Vec<R>, E>
where
    Callback: FnMut(usize, &A, &B) -> Result<R, E>,
{
    let mut results = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        results.push(visit(i, parameters, inputs)?);
        i += 1;
    }
    Ok(results)
}

// Each row acts on two adjacent cells. Keep the two matrix accesses
// explicit so the verifier has one evaluation order for every input.
fn lane<F: Field>(
    width: usize,
    pair: &MatrixPair<F>,
    values: &[F],
    offset: usize,
    row: usize,
) -> F {
    let mut sum = F::zero();
    let mut j = 0;
    while j < width {
        let m = row * width + j;
        let x = pair.zero.values()[m] * values[offset + j];
        let y = pair.one.values()[m] * values[offset + width + j];
        sum = sum + (x + y);
        j += 1;
    }
    sum
}

fn layer<F: Field>(width: usize, pair: &MatrixPair<F>, values: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(values.len() / 2);
    let mut i = 0;
    while i < values.len() / 2 {
        out.push(lane(
            width,
            pair,
            values,
            (i / width) * 2 * width,
            i % width,
        ));
        i += 1;
    }
    out
}

pub(crate) fn evaluate<F: Field>(
    table: &PackedTable<F>,
    query: &[MatrixPair<F>],
) -> Result<Vec<F>, ShapeError> {
    if table.num_vars() != query.len() {
        return Err(ShapeError("verifier query length"));
    }
    let width = table.width();
    let mut values = table.values().to_vec();
    let mut i = 0;
    while i < query.len() {
        query[i].validate(width)?;
        values = layer(width, &query[i], &values);
        i += 1;
    }
    Ok(values)
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::Goldilocks as F;
    use serde::Serialize;

    fn encoded(v: &impl Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
    }

    #[test]
    fn query_words_and_next_challenge() {
        for (name, vars) in [
            (&b"canonical key-switch virtual input challenges v16"[..], 8),
            (&b"accumulator independent lane challenges"[..], 18),
            (&b"HasteBoots v17 final_acc poly q"[..], 7),
            (b"empty", 0),
        ] {
            for width in [4, 8, 16] {
                let new = || Transcript::<F>::new_classical_atomic_columns(&[9; 64]);
                let mut actual = new();
                let mut reference = new();
                let got = point(&mut actual, vars, width, name).unwrap();
                let mut want = Vec::with_capacity(vars);
                for _ in 0..vars {
                    let row = reference.get_vec_challenge(name, width);
                    want.push(challenge_pair(&row).unwrap());
                }
                assert_eq!(encoded(&got), encoded(&want));
                assert_eq!(
                    encoded(&actual.get_challenge(b"next")),
                    encoded(&reference.get_challenge(b"next"))
                );
            }
        }
    }

    #[test]
    fn visits_once_and_stops_on_first_error() {
        for gates in [0, 1, 2, 3, 64, 1024] {
            let inputs: Vec<_> = (0..gates).map(|i| 7 * i + 3).collect();
            let parameter = 27;
            for stop in 0..=gates {
                let mut next = 0;
                let result = visit_gates(gates, &parameter, &inputs, &mut |g, p, src| {
                    assert_eq!(g, next);
                    assert!(std::ptr::eq(p, &parameter) && std::ptr::eq(src, &inputs));
                    assert_eq!(src[g], 7 * g + 3);
                    next += 1;
                    if g == stop { Err(g) } else { Ok((g, src[g])) }
                });
                assert_eq!(next, gates.min(stop + 1));
                let expected = if stop == gates {
                    Ok(inputs.iter().copied().enumerate().collect::<Vec<_>>())
                } else {
                    Err(stop)
                };
                assert_eq!(result, expected);
            }
        }
    }
}
