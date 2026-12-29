//! Gate indices are consecutive bits of the scalar point. Remove those
//! bits for the common query and evaluate only the non-padding gates.
use crate::packed_extension as bridge;
use algebra::matrix_weighted::ShapeError;
use algebra::{AbstractExtensionField, Field};

pub(super) fn split_point<EF: Field>(
    point: &[EF],
    split: usize,
    bits: usize,
) -> (Vec<EF>, Vec<EF>) {
    let mut scalar = Vec::with_capacity(point.len());
    let mut gates = Vec::with_capacity(bits);
    let mut i = 0;
    while i < point.len() {
        if i < split || i >= split + bits {
            scalar.push(point[i]);
        } else {
            gates.push(point[i]);
        }
        i += 1;
    }
    (scalar, gates)
}

fn gate_weight<EF: Field>(mut index: usize, gates: &[EF]) -> EF {
    let mut weight = EF::one();
    let mut i = 0;
    while i < gates.len() {
        let r = gates[i];
        let factor = if index % 2 == 0 { EF::one() - r } else { r };
        weight = weight * factor;
        index /= 2;
        i += 1;
    }
    weight
}

pub(super) fn gate_eq_weights<EF: Field>(num_gates: usize, gates: &[EF]) -> Vec<EF> {
    let mut weights = Vec::with_capacity(num_gates);
    let mut g = 0;
    while g < num_gates {
        weights.push(gate_weight(g, gates));
        g += 1;
    }
    weights
}

fn projected<F: Field, EF: AbstractExtensionField<F>>(
    query: &bridge::Query<F>,
    width: usize,
    input: &[F],
) -> Result<EF, ShapeError> {
    if query.post_matrix.is_none() {
        bridge::element::<F, EF>(width, input)
    } else {
        bridge::element::<F, EF>(width, &query.apply(input, width)?)
    }
}

fn combined_slot<F: Field, EF: AbstractExtensionField<F>>(
    query: &bridge::Query<F>,
    width: usize,
    s: usize,
    weights: &[EF],
    per_gate: &[Vec<Vec<F>>],
) -> Result<EF, ShapeError> {
    let mut combined = EF::zero();
    let mut g = 0;
    while g < per_gate.len() {
        let value = projected::<F, EF>(query, width, &per_gate[g][s])?;
        combined = combined + weights[g] * value;
        g += 1;
    }
    Ok(combined)
}

pub(super) fn matches<F: Field, EF: AbstractExtensionField<F>>(
    query: &bridge::Query<F>,
    width: usize,
    slots: usize,
    gates: &[EF],
    per_gate: &[Vec<Vec<F>>],
    claimed: &[Vec<F>],
) -> Result<bool, ShapeError> {
    let weights = gate_eq_weights(per_gate.len(), gates);
    let mut s = 0;
    while s < slots {
        let combined = combined_slot::<F, EF>(query, width, s, &weights, per_gate)?;
        let expected = projected::<F, EF>(query, width, &claimed[s])?;
        if combined != expected {
            return Ok(false);
        }
        s += 1;
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks as F, GoldilocksExtension6 as E};
    use num_traits::{One, Zero};

    fn value(n: usize) -> E {
        E::from_base_slice(&std::array::from_fn::<_, 6, _>(|j| {
            F::new((n * 17 + j) as u64)
        }))
    }

    #[test]
    fn projections_match_boolean_basis() {
        for (base, split, slots) in [(21, 10, 18), (11, 11, 25)] {
            for count in [1usize, 2, 3, 4, 5, 9, 31, 1024] {
                let bits = count.next_power_of_two().ilog2() as usize;
                let point: Vec<_> = (1..=base + bits).map(value).collect();
                let (scalar, gates) = split_point(&point, split, bits);
                assert_eq!(scalar, [&point[..split], &point[split + bits..]].concat());
                assert_eq!(gates, &point[split..split + bits]);
                let expected: Vec<E> = (0..count)
                    .map(|i| {
                        gates.iter().enumerate().fold(E::one(), |w, (bit, &g)| {
                            w * if i >> bit & 1 == 1 { g } else { E::one() - g }
                        })
                    })
                    .collect();
                assert_eq!(gate_eq_weights(count, &gates), expected);
                let q = bridge::scalar_query::<F, E>(base - 3, 8, &scalar).unwrap();
                let mut seen = vec![E::zero(); slots];
                let mut data = Vec::new();
                for (i, &w) in expected.iter().enumerate() {
                    let mut gate = Vec::new();
                    for (s, total) in seen.iter_mut().enumerate() {
                        let x = value(i * slots + s + 1);
                        *total += w * x;
                        gate.push(bridge::vector::<F, E>(8, x).unwrap());
                    }
                    data.push(gate);
                }
                let mut claimed: Vec<_> = seen
                    .into_iter()
                    .map(|x| bridge::vector::<F, E>(8, x).unwrap())
                    .collect();
                assert!(matches(&q, 8, slots, &gates, &data, &claimed).unwrap());
                claimed[slots - 1][5] += F::one();
                assert!(!matches(&q, 8, slots, &gates, &data, &claimed).unwrap());
                claimed[slots - 1][7] += F::one();
                assert!(matches(&q, 8, slots, &gates, &data, &claimed).is_err());
            }
        }
    }
}
