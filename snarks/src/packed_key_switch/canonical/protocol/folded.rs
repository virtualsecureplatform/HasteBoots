//! Common verifier for the shared-key products in both roles.
use super::*;
use algebra::matrix_weighted::MatrixPair;

fn powers<F: Field>(tau: F, count: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(count);
    let mut p = F::one();
    let mut i = 0;
    while i < count {
        out.push(p);
        p *= tau;
        i += 1;
    }
    out
}

/// A single gate uses one row and consumes no challenge.
pub(crate) fn fold_weights<F: Field>(
    trans: &mut Transcript<F>,
    count: usize,
    degree: usize,
    rotation: bool,
) -> Vec<Vec<F>> {
    let mut out = Vec::new();
    if count <= 1 {
        out.push(powers(F::one(), count));
        return out;
    }
    let n = if degree >= 6 { 6 } else { 3 };
    let taus = if rotation {
        trans.get_vec_challenge(b"HasteBoots Role-0 shared-key fold taus v16", n)
    } else {
        trans.get_vec_challenge(b"HasteBoots shared-key fold taus v16", n)
    };
    let mut c = 0;
    while c < n {
        out.push(powers(taus[c], count));
        c += 1;
    }
    out
}

fn folded_lane<F: Field>(
    gates: &[Vec<Vec<Vec<F>>>],
    weights: &[F],
    slot: usize,
    fold: usize,
    lane: usize,
) -> F {
    let mut value = F::zero();
    let mut g = 0;
    while g < weights.len() {
        value += weights[g] * gates[g][slot][fold][lane];
        g += 1;
    }
    value
}

fn folded_row<F: Field>(
    width: usize,
    gates: &[Vec<Vec<Vec<F>>>],
    weights: &[F],
    slot: usize,
    fold: usize,
) -> Vec<F> {
    let mut row = Vec::with_capacity(width);
    let mut lane = 0;
    while lane < width {
        row.push(folded_lane(gates, weights, slot, fold, lane));
        lane += 1;
    }
    row
}

// Even factors come from the gate combination, odd factors from the key.
// The last factor is the combined output. The caller validates the arrays.
fn factors<F, H, P>(
    pcs: &P,
    width: usize,
    proof: &SharedKeyFoldedRelationProof<F>,
    weights: &[F],
    count: usize,
    fold: usize,
) -> Vec<Vec<F>>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let mut out = Vec::with_capacity(2 * count + 1);
    let mut i = 0;
    while i <= count {
        let row = folded_row(width, &proof.gate_coeff_ntt_values, weights, i, fold);
        out.push(pcs.normalize_values(row));
        if i < count {
            out.push(proof.key_values[i][fold].clone());
        }
        i += 1;
    }
    out
}

pub(crate) fn verify_shared<F, H, P>(
    trans: &mut Transcript<F>,
    pcs: &P,
    shape: &PackedShape<F>,
    proof: &SharedKeyFoldedRelationProof<F>,
    weights: &[Vec<F>],
    count: usize,
) -> Result<Vec<Vec<MatrixPair<F>>>, sumcheck::error::Error>
where
    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,
{
    let mut queries = Vec::with_capacity(weights.len());
    let mut c = 0;
    while c < weights.len() {
        let sub = packed_zero::verify(trans, shape, &proof.checks[c])?;
        let values = factors::<F, H, P>(pcs, shape.width, proof, &weights[c], count, c);
        sub.check(shape, &values)?;
        queries.push(sub.query);
        c += 1;
    }
    Ok(queries)
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks as F, GoldilocksExtension6 as E};
    use pcs::{matrix_weighted::whir::Parameters, utils::hash::Shake256Hash as H};

    fn encoded(v: &impl Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
    }

    #[test]
    fn folded_raw_words_and_next_draw() {
        let pcs = Parameters::<F, E>::new(8, 8, 2, 128).unwrap();
        let mut counter = 0u64;
        let mut lane = || {
            counter += 1;
            F::new(
                [
                    0,
                    F::MODULUS_VALUE,
                    F::MODULUS_VALUE + 1,
                    u64::MAX,
                    counter.wrapping_mul(0x8238_675b_e70a_89f9),
                ][(counter % 5) as usize],
            )
        };
        for (rotation, d) in [(true, 16), (false, 13)] {
            for k in [1, 2, 3, 16, 1024] {
                for degree in [4, 6] {
                    let new_trans = || Transcript::<F>::new_classical_atomic_columns(&[7; 64]);
                    let mut trans = new_trans();
                    let mut old = new_trans();
                    let weights = fold_weights(&mut trans, k, degree, rotation);
                    let reference: Vec<Vec<_>> = if k == 1 {
                        vec![vec![F::new(1)]]
                    } else {
                        let name: &[u8] = if rotation {
                            b"HasteBoots Role-0 shared-key fold taus v16"
                        } else {
                            b"HasteBoots shared-key fold taus v16"
                        };
                        old.get_vec_challenge(name, if degree >= 6 { 6 } else { 3 })
                            .into_iter()
                            .map(|tau| {
                                let mut value = F::new(1);
                                (0..k)
                                    .map(|_| {
                                        let out = value;
                                        value *= tau;
                                        out
                                    })
                                    .collect()
                            })
                            .collect()
                    };
                    assert_eq!(encoded(&weights), encoded(&reference));
                    assert_eq!(
                        encoded(&trans.get_challenge(b"next")),
                        encoded(&old.get_challenge(b"next"))
                    );
                    let mut rows = |n: usize| {
                        (0..n)
                            .map(|_| {
                                (0..weights.len())
                                    .map(|_| (0..8).map(|_| lane()).collect())
                                    .collect()
                            })
                            .collect()
                    };
                    let proof = SharedKeyFoldedRelationProof {
                        checks: Vec::new(),
                        key_values: rows(d),
                        gate_coeff_ntt_values: (0..k).map(|_| rows(d + 1)).collect(),
                    };
                    for (c, scales) in reference.iter().enumerate() {
                        let mut combined = vec![vec![F::new(0); 8]; d + 1];
                        for g in 0..k {
                            for i in 0..=d {
                                for j in 0..8 {
                                    combined[i][j] +=
                                        scales[g] * proof.gate_coeff_ntt_values[g][i][c][j];
                                }
                            }
                        }
                        let mut expected = Vec::new();
                        for i in 0..d {
                            expected.push(combined[i].clone());
                            expected.push(proof.key_values[i][c].clone());
                        }
                        expected.push(combined[d].clone());
                        let actual = factors::<F, H, _>(&pcs, 8, &proof, weights[c].as_slice(), d, c);
                        assert_eq!(encoded(&expected), encoded(&actual));
                    }
                }
            }
        }
    }
}
