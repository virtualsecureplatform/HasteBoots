use super::*;
use algebra::{Field, Goldilocks as F, matrix_weighted::Matrix};
use serde::Serialize;

type Stage = DeferredStageClaim<F>;

fn binary(v: &impl Serialize) -> Vec<u8> {
    bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
}

fn blank(indices: Vec<usize>, n: usize, transformed: bool) -> Stage {
    Stage {
        table_indices: indices,
        queries: vec![Vec::new(); n],
        values_per_table: Vec::new(),
        ntt_poly_size: transformed.then_some(1024),
    }
}

fn line(i: usize) -> Vec<F> {
    (0..8)
        .map(|j| F::new(u64::MAX - (i * 8 + j) as u64))
        .collect()
}

fn matrix(i: usize) -> Vec<MatrixPair<F>> {
    vec![MatrixPair {
        zero: Matrix::new(2, line(i)[..4].to_vec()).unwrap(),
        one: Matrix::new(2, line(i)[4..].to_vec()).unwrap(),
    }]
}

#[test]
fn shared_stages_reject_unconsumed_or_missing_rows() {
    let coefficients = vec![vec![vec![line(0)]; 2]; 2];
    let keys = vec![vec![line(1)]];
    let evaluations = vec![vec![line(2); 2]; 2];
    let accepts = |cs: &[Vec<Vec<Vec<F>>>], ks: &[Vec<Vec<F>>], es: &[Vec<Vec<F>>]| {
        assemble(
            2,
            false,
            1,
            3,
            1,
            1024,
            vec![matrix(0)],
            cs,
            ks,
            matrix(1),
            es,
            Vec::new(),
            Vec::new(),
        )
        .is_ok()
    };
    assert!(accepts(&coefficients, &keys, &evaluations));
    for width in [1, 3] {
        let mut cs = coefficients.clone();
        cs[1].resize(width, vec![line(3)]);
        assert!(!accepts(&cs, &keys, &evaluations));
        let mut es = evaluations.clone();
        es[1].resize(width, line(4));
        assert!(!accepts(&coefficients, &keys, &es));
        let mut ks = keys.clone();
        ks.resize(width - 1, vec![line(1)]);
        assert!(!accepts(&coefficients, &ks, &evaluations));
        let mut cs = coefficients.clone();
        cs.resize(width, coefficients[0].clone());
        assert!(!accepts(&cs, &keys, &evaluations));
        let mut es = evaluations.clone();
        es.resize(width, evaluations[0].clone());
        assert!(!accepts(&coefficients, &keys, &es));
    }
}

#[test]
fn shared_stage_order_and_raw_words() {
    for (digits, first, borrows) in [(16, 18, 2), (16, 17, 2), (13, 14, 12)] {
        for k in [1, 2, 3, 16, 1024] {
            let key = digits == 13;
            let rows = digits + borrows;
            let stride = first + borrows;
            let trials = if k == 1 { 1 } else { 6 };
            let inputs: Vec<_> = (0..if key { k } else { 0 })
                .map(|g| blank(vec![g], 1, false))
                .collect();
            let tail: Vec<_> = (0..k).map(|g| blank(vec![g + 200], 2, false)).collect();
            let product: Vec<_> = (0..trials).map(matrix).collect();
            let lookup = matrix(301);
            let column = |j| {
                (0..trials)
                    .map(|i| line(trials * j + i))
                    .collect::<Vec<_>>()
            };
            let keys: Vec<_> = (0..digits).map(column).collect();
            let coeffs: Vec<Vec<_>> = (0..k)
                .map(|g| (0..=digits).map(|j| column(g * stride + j)).collect())
                .collect();
            let evals: Vec<Vec<_>> = (0..k)
                .map(|g| (0..rows).map(|j| line(rows * g + j)).collect())
                .collect();
            let stages = assemble(
                k,
                key,
                digits,
                first,
                borrows,
                1024,
                product.clone(),
                &coeffs,
                &keys,
                lookup.clone(),
                &evals,
                inputs.clone(),
                tail,
            )
            .unwrap();
            let lead = inputs.len();
            assert_eq!(stages.len(), lead + 3 + k);
            for (g, s) in stages[..lead].iter().enumerate() {
                assert_eq!(s.table_indices, [g]);
            }
            for (g, s) in stages[lead + 3..].iter().enumerate() {
                assert_eq!(s.table_indices, [g + 200]);
            }
            let c = &stages[lead];
            let b = &stages[lead + 1];
            let r = &stages[lead + 2];
            assert_eq!(c.ntt_poly_size, Some(1024));
            assert_eq!(b.ntt_poly_size, None);
            assert_eq!(r.ntt_poly_size, None);
            assert_eq!(binary(&c.queries), binary(&product));
            assert_eq!(binary(&b.queries), binary(&product));
            assert_eq!(binary(&r.queries), binary(&[lookup].as_slice()));
            assert_eq!(
                b.table_indices,
                (k * stride..k * stride + digits).collect::<Vec<_>>()
            );
            assert_eq!(binary(&b.values_per_table), binary(&keys));
            assert_eq!(c.table_indices.len(), k * (digits + 1));
            assert_eq!(r.table_indices.len(), k * rows);
            assert_eq!(c.values_per_table.len(), c.table_indices.len());
            assert_eq!(r.values_per_table.len(), r.table_indices.len());
            for g in 0..k {
                for i in 0..=digits {
                    let j = (digits + 1) * g + i;
                    assert_eq!(c.table_indices[j], stride * g + i);
                    assert_eq!(binary(&c.values_per_table[j]), binary(&coeffs[g][i]));
                }
                for i in 0..rows {
                    let j = rows * g + i;
                    let slot = if i < digits { i } else { first + (i - digits) };
                    assert_eq!(r.table_indices[j], stride * g + slot);
                    assert_eq!(
                        binary(&r.values_per_table[j]),
                        binary(&[&evals[g][i]].as_slice())
                    );
                }
            }
        }
    }
}

#[test]
fn direct_schedule_preserves_first_aliases() {
    let mut commitments: Vec<_> = (0..36).map(|root| Commitment { root }).collect();
    commitments[5].root = 2;
    commitments[34].root = 2;
    commitments[35].root = 7;
    let roots = commitments.iter().collect::<Vec<_>>();
    let (full, half) = LiftRowLayout::pbs_padded_pair(728, 8);
    let mut layouts: Vec<_> = (0..36)
        .map(|i| {
            if (16..34).contains(&i) {
                full.clone()
            } else {
                half.clone()
            }
        })
        .collect();
    let mut s = vec![
        blank((0..17).collect(), 1, true),
        blank((18..34).collect(), 1, false),
        blank((0..16).filter(|i| *i != 5).collect(), 1, false),
        blank(vec![17], 14, false),
        blank(vec![16], 2, false),
        blank(vec![17], 1, true),
        blank((0..8).collect(), 1, true),
        blank((8..16).collect(), 1, true),
    ];
    let valid = |s: &[Stage], layouts: &[LiftRowLayout]| {
        checked(1024, 728, 8, 6, 1, true, true, false, 8, &roots, s, layouts).is_ok()
    };
    assert!(valid(&s, &layouts));
    s[2].table_indices[2] = 5;
    assert!(!valid(&s, &layouts));
    s[2].table_indices[2] = 2;
    s[2].table_indices.swap(0, 1);
    assert!(!valid(&s, &layouts));
    s[2].table_indices.swap(0, 1);
    s[3].queries.pop();
    assert!(!valid(&s, &layouts));
    s[3].queries.push(vec![]);
    s[5].ntt_poly_size = Some(512);
    assert!(!valid(&s, &layouts));
    s[5].ntt_poly_size = Some(1024);
    assert!(valid(&s, &layouts));
    layouts[0].row_map[3] = Some(0);
    assert!(!valid(&s, &layouts));
}

#[test]
fn direct_factors_and_retained_indices() {
    for (d, key, borrows) in [(16, 18, 2), (13, 14, 12)] {
        let qs = vec![matrix(0)];
        let gkr = vec![matrix(100)];
        let factors = (0..2 * d + 1).map(|i| vec![line(i)]).collect::<Vec<_>>();
        let pre = if d == 13 {
            vec![blank((0..d).collect(), 1, false)]
        } else {
            vec![]
        };
        for omit in 0..=d + borrows {
            let reps: Vec<_> = (0..d + borrows).filter(|&i| i != omit).collect();
            let values: Vec<_> = reps.iter().map(|&i| vec![line(i + 100)]).collect();
            let Ok(stages) = direct_stages(
                d,
                key,
                1024,
                borrows,
                (qs.clone(), factors.clone()),
                (reps.clone(), gkr.clone(), values.clone()),
                pre.clone(),
            ) else {
                panic!("valid direct claims rejected");
            };
            assert_eq!(stages.len(), pre.len() + 3);
            let c = &stages[pre.len()];
            let b = &stages[pre.len() + 1];
            let r = &stages[pre.len() + 2];
            assert_eq!(c.table_indices, (0..=d).collect::<Vec<_>>());
            assert_eq!(b.table_indices, (key..key + d).collect::<Vec<_>>());
            assert_eq!(
                r.table_indices,
                reps.into_iter()
                    .map(|i| if i < d { i } else { key + i })
                    .collect::<Vec<_>>()
            );
            assert_eq!(binary(&c.queries), binary(&qs));
            assert_eq!(binary(&b.queries), binary(&qs));
            assert_eq!(binary(&r.queries), binary(&gkr));
            assert_eq!(
                binary(&c.values_per_table),
                binary(&factors.iter().step_by(2).collect::<Vec<_>>())
            );
            assert_eq!(
                binary(&b.values_per_table),
                binary(&factors.iter().skip(1).step_by(2).collect::<Vec<_>>())
            );
            assert_eq!(binary(&r.values_per_table), binary(&values));
        }
        assert!(matches!(
            direct_stages(
                d,
                key,
                1024,
                borrows,
                (qs.clone(), factors),
                (vec![d + borrows], gkr.clone(), vec![vec![line(200)]]),
                pre.clone()
            ),
            Err(ClaimError::Source)
        ));
        assert!(matches!(
            direct_stages(
                d,
                key,
                1024,
                borrows,
                (qs, vec![]),
                (vec![], gkr, vec![]),
                pre
            ),
            Err(ClaimError::Factors)
        ));
    }
}

#[test]
fn batched_schedule_rejects_misplaced_stages() {
    let (full, half) = LiftRowLayout::pbs_padded_pair(728, 8);
    for k in [2, 3, 1024] {
        let storage = (0..20 * k + 16)
            .map(|root| Commitment { root })
            .collect::<Vec<_>>();
        let roots = storage.iter().collect::<Vec<_>>();
        let layouts = (0..20 * k + 16)
            .map(|i| {
                if i < 20 * k && !(16..18).contains(&(i % 20)) {
                    half.clone()
                } else {
                    full.clone()
                }
            })
            .collect::<Vec<_>>();
        let mut s = vec![
            blank(
                (0..k)
                    .flat_map(|g| (0..17).map(move |j| 20 * g + j))
                    .collect(),
                6,
                true,
            ),
            blank((20 * k..20 * k + 16).collect(), 6, false),
            blank(
                (0..k)
                    .flat_map(|g| (0..16).chain(18..20).map(move |j| 20 * g + j))
                    .collect(),
                1,
                false,
            ),
        ];
        for g in 0..k {
            let b = 20 * g;
            s.extend([
                blank(vec![b + 17], 14, false),
                blank(vec![b + 16], 2, false),
                blank(vec![b + 17], 1, true),
                blank((b..b + 8).collect(), 1, true),
                blank((b + 8..b + 16).collect(), 1, true),
            ]);
        }
        let valid = |s: &[Stage]| {
            checked(
                1024, 728, 8, 6, k, true, false, false, 8, &roots, s, &layouts,
            )
            .is_ok()
        };
        assert!(valid(&s));
        s[2].table_indices[18 * k - 1] -= 1;
        assert!(!valid(&s));
        s[2].table_indices[18 * k - 1] += 1;
        s.swap(3, 8);
        assert!(!valid(&s));
        s.swap(3, 8);
        s.pop();
        assert!(!valid(&s));
    }
}

#[test]
fn commitment_order_preserves_occurrences() {
    // Equal digests in different objects must still occupy separate columns.
    let commit = |i: u32| Commitment { root: i % 3 };
    let keys = (0..15).map(commit).collect::<Vec<_>>();
    let params = ();
    let public = keys
        .iter()
        .map(|commitment| CanonicalVerifierOracle {
            parameters: &params,
            commitment,
        })
        .collect::<Vec<_>>();
    for gates in [1, 2, 3, 16, 1024] {
        let coefficients: Vec<Vec<_>> = (0..gates).map(|_| (0..16).map(commit).collect()).collect();
        let inputs: Vec<_> = (0..gates).map(|i| commit(i as u32)).collect();
        let borrows: Vec<Vec<_>> = (0..gates).map(|_| (0..12).map(commit).collect()).collect();
        for with_input in [false, true] {
            let optional = with_input.then_some(&inputs[..]);
            let stride = 16 + usize::from(with_input) + 12;
            let actual =
                batch_roots(gates, stride, &coefficients, optional, &borrows, &public).unwrap();
            let mut expected = Vec::new();
            for i in 0..gates {
                expected.extend(&coefficients[i]);
                if with_input {
                    expected.push(&inputs[i]);
                }
                expected.extend(&borrows[i]);
            }
            expected.extend(&keys);
            assert_eq!(actual.len(), expected.len());
            assert!(
                actual
                    .iter()
                    .zip(expected)
                    .all(|(a, b)| std::ptr::eq(*a, b))
            );

            let input = with_input.then_some(&inputs[0]);
            let actual = direct_roots(&coefficients[0], input, &public, &borrows[0]);
            let expected = coefficients[0]
                .iter()
                .chain(input)
                .chain(&keys)
                .chain(&borrows[0]);
            assert_eq!(actual.len(), stride + keys.len());
            assert!(
                actual
                    .into_iter()
                    .zip(expected)
                    .all(|(a, b)| std::ptr::eq(a, b))
            );
        }
    }
}

#[test]
fn reject_misplaced_commitment_boundaries() {
    let roots = |w: usize| (0..w).map(|root| Commitment { root }).collect::<Vec<_>>();
    for (d, count, with_input) in [(16, 2, true), (16, 2, false), (13, 12, false)] {
        let keys = roots(d);
        let params = ();
        let public = crate::packed_oracle::key_columns(&params, &keys);
        let inputs = roots(2);
        let optional = with_input.then_some(&inputs[..]);
        let stride = d + 1 + count + usize::from(with_input);
        let build = |widths: [usize; 2], carries: [usize; 2]| {
            batch_roots(
                2,
                stride,
                &widths.map(roots),
                optional,
                &carries.map(roots),
                &public,
            )
            .is_ok()
        };
        assert!(build([d + 1; 2], [count; 2]));
        assert!(!build([d, d + 2], [count; 2]));
        assert!(!build([d + 1; 2], [count + 1, count - 1]));
        assert!(!build([d; 2], [count + 1; 2]));
        let coefficients = [roots(d + 1), roots(d + 1)];
        let borrows = [roots(count), roots(count)];
        assert!(batch_roots(0, stride, &[], None, &[], &public).is_err());
        assert!(batch_roots(2, stride, &coefficients, optional, &[], &public).is_err());
        assert!(
            batch_roots(
                2,
                stride,
                &coefficients,
                Some(&inputs[..1]),
                &borrows,
                &public
            )
            .is_err()
        );
    }
}
