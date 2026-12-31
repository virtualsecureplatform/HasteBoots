//! BatchFold authenticates one common multilinear point across all physical
//! rows. A tree can cover several tables and key slots may be interleaved
//! with witness slots. Keep the table order for the algebra and the group
//! order for Merkle openings. Both orders are fixed before taking samples.
use super::*;
use std::path::Path;
use std::sync::Arc;

pub(crate) struct Code(Setup);

/// Rows in a joint tree, in the same order as they appeared at commitment.
pub(crate) struct Group {
    pub root: Digest512,
    pub rows: Vec<usize>,
}

pub(crate) struct Claim<'a> {
    // Drawn from the BatchFold child after binding roots, layouts, slot
    // assignments, targets and the common evaluation point.
    pub seed: &'a [u8; 64],
    pub groups: &'a [Group],
    pub point: &'a [E],
    pub targets: &'a [E],
}

#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Authentication {
    answers: Vec<E>,
    base: Vec<Opening>,
    roots: Vec<Digest512>,
    extensions: Vec<Round>,
    final_table: Vec<E>,
}

impl Code {
    pub(crate) fn load_pair(path: &Path) -> std::io::Result<[Self; 2]> {
        setup::load_pair(path).map(|pair| pair.map(Self))
    }

    #[cfg(test)]
    pub(crate) fn fixture(rotation: bool) -> Self {
        Self(Setup::new(rotation))
    }

    pub(crate) fn tag(&self) -> Digest512 {
        self.0.tag
    }

    pub(crate) fn base_draws(&self) -> usize {
        self.0.stages[0].draws
    }

    pub(crate) fn k(&self) -> usize {
        self.0.stages[0].plan.k
    }

    pub(crate) fn n(&self) -> usize {
        self.0.stages[0].plan.n
    }

    pub(crate) fn commit(&self, rows: &[&[F]], cache: bool) -> (Arc<MerkleTree<H>>, Vec<Vec<F>>) {
        let Oracle { tree, lanes } = columns::commit(&self.0.stages[0].plan, rows, cache);
        (Arc::new(tree), lanes)
    }

    fn transcript(&self, claim: &Claim<'_>) -> Tape {
        let mut tape = Tape(self.0.tag);
        tape.bind(128, b"hayate/prs/batchfold/v1");
        tape.bind(129, claim.seed);
        tape.fields(1, claim.point);
        tape.fields(2, claim.targets);
        tape
    }

    pub(crate) fn prove(
        &self,
        claim: &Claim<'_>,
        mut w: Vec<E>,
        rows: &[&[F]],
        codewords: &[&[F]],
        trees: &[&MerkleTree<H>],
    ) -> (Authentication, Digest512) {
        assert_eq!(rows.len(), claim.targets.len());
        assert!(codewords.is_empty() || codewords.len() == rows.len());
        assert_eq!(trees.len(), claim.groups.len());
        let mut tape = self.transcript(claim);
        let stages = &self.0.stages;
        let head = &stages[0];
        let points = tape.points(head);
        let answers = points
            .par_iter()
            .map(|point| {
                let w = eq(point);
                rows.par_iter()
                    .map(|row| E::dot_base(&w, row))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
            .concat();
        tape.fields(6, &answers);
        // There is no power-of-two requirement on the number of physical
        // rows. Sample a separate scalar per row before folding them.
        let mix = tape.draw(7, rows.len());
        let mut a = combine(rows, &mix, self.k());
        let mut value = E::dot_ext(&mix, claim.targets);
        assert_eq!(w.len(), self.k());
        let mut proof = Authentication {
            answers,
            base: Vec::new(),
            roots: Vec::new(),
            extensions: Vec::new(),
            final_table: Vec::new(),
        };
        let mut points = points;
        let mut mix = mix;
        let mut prior: Option<Oracle> = None;
        for (i, pair) in stages.windows(2).enumerate() {
            let (s, child) = (&pair[0], &pair[1]);
            let child_oracle = Oracle::extension(child, &a);
            let root = child_oracle.tree.root;
            proof.roots.push(root);
            tape.bind(8, root.as_ref());
            let child_points = tape.points(child);
            let child_answers = child_points
                .par_iter()
                .map(|p| {
                    let w = eq(p);
                    a.chunks_exact(child.plan.k)
                        .map(|row| E::dot_ext(&w, row))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
                .concat();
            tape.fields(6, &child_answers);
            let ids = tape.indices(s);
            let (answers, observed) = if let Some(oracle) = prior {
                let opening = oracle.open(&ids);
                let observed = opening.values(&ids, &mix, false).unwrap();
                let round = &mut proof.extensions[i - 1];
                round.opening = opening;
                (&round.answers, observed)
            } else {
                let sampled = if codewords.is_empty() {
                    Some(columns::query(&s.plan, rows, &ids))
                } else {
                    None
                };
                let at = |row: usize, j: usize| match &sampled {
                    Some(values) => values[row][j],
                    None => codewords[row][ids[j]],
                };
                proof.base = claim
                    .groups
                    .iter()
                    .zip(trees)
                    .map(|(group, tree)| {
                        let symbols = (0..ids.len())
                            .flat_map(|j| group.rows.iter().map(move |&row| at(row, j)))
                            .collect();
                        Opening {
                            symbols,
                            path: tree.query_multi(&ids),
                        }
                    })
                    .collect();
                let observed = combine_openings(&proof.base, claim.groups, &ids, &mix).unwrap();
                (&proof.answers, observed)
            };
            let claims = Claims::new(value, points, answers, &mix, ids, observed);
            tape.fields(9, &claims.values);
            let (sum, coeff) = claims.batch(&mut tape);
            claims.materialize(&s.plan, &mut w, &coeff);
            value = sum;
            let mut polys = Vec::new();
            let mut gamma = Vec::new();
            for _ in 0..child.rows.ilog2() {
                let poly = polynomial(&a, &w, child.plan.k);
                polys.push(poly);
                tape.fields(10, &poly);
                let z = tape.draw(11, 1)[0];
                gamma.push(z);
                value = next(value, poly, z);
                fold_rows(&mut a, child.plan.k, z);
                fold_rows(&mut w, child.plan.k, z);
            }
            let last = i + 2 == stages.len();
            let opening = if last {
                assert_eq!(E::dot_ext(&w, &a), value, "projected BatchFold terminal");
                tape.fields(12, &a);
                child_oracle.open(&tape.indices(child))
            } else {
                Opening {
                    symbols: Vec::new(),
                    path: MerkleMultiProof {
                        aux_hashes: Vec::new(),
                    },
                }
            };
            proof.extensions.push(Round {
                answers: child_answers,
                polys,
                opening,
            });
            mix = eq(&gamma);
            points = child_points;
            prior = Some(child_oracle);
        }
        proof.final_table = a;
        (proof, tape.0)
    }

    pub(crate) fn verify(&self, claim: &Claim<'_>, proof: &Authentication) -> Option<Digest512> {
        let stages = &self.0.stages;
        let head = &stages[0];
        let last = stages.last()?;
        let width = claim.targets.len();
        if width == 0
            || claim.point.len() != head.plan.k.ilog2() as usize
            || proof.answers.len() != head.samples.checked_mul(width)?
            || proof.base.len() != claim.groups.len()
            || proof.extensions.len() != stages.len() - 1
            || proof.roots.len() != stages.len() - 1
            || proof.final_table.len() != last.plan.k
        {
            return None;
        }
        for (s, round) in stages[1..].iter().zip(&proof.extensions) {
            if round.answers.len() != s.samples * s.rows
                || round.polys.len() != s.rows.ilog2() as usize
            {
                return None;
            }
        }
        let mut tape = self.transcript(claim);
        let mut points = tape.points(head);
        tape.fields(6, &proof.answers);
        let mut mix = tape.draw(7, width);
        let mut value = E::dot_ext(&mix, claim.targets);
        let mut residual = Residual::at_point(claim.point);
        for (i, s) in stages.iter().enumerate() {
            let child = stages.get(i + 1);
            let child_points = if let Some(next) = child {
                tape.bind(8, proof.roots[i].as_ref());
                let next_points = tape.points(next);
                tape.fields(6, &proof.extensions[i].answers);
                next_points
            } else {
                tape.fields(12, &proof.final_table);
                Vec::new()
            };
            let ids = tape.indices(s);
            let (answers, observed) = if i == 0 {
                if !claim
                    .groups
                    .par_iter()
                    .zip(&proof.base)
                    .all(|(group, opening)| {
                        sparse::authenticate(
                            opening,
                            &group.root,
                            s.plan.n.ilog2() as usize,
                            &ids,
                            group.rows.len(),
                        )
                    })
                {
                    return None;
                }
                (
                    &proof.answers,
                    combine_openings(&proof.base, claim.groups, &ids, &mix)?,
                )
            } else {
                let round = &proof.extensions[i - 1];
                if !round
                    .opening
                    .authenticate(s, &proof.roots[i - 1], &ids, false)
                {
                    return None;
                }
                (&round.answers, round.opening.values(&ids, &mix, false)?)
            };
            let claims = Claims::new(value, points, answers, &mix, ids, observed);
            let Some(child) = child else {
                let a = &proof.final_table;
                if E::dot_ext(&residual.finish_point(), a) != claims.value {
                    return None;
                }
                for (point, &target) in claims.points.iter().zip(&claims.values) {
                    if E::dot_ext(&eq(point), a) != target {
                        return None;
                    }
                }
                let good = (0..E::D).into_par_iter().all(|d| {
                    let coordinates = a.iter().map(|x| x.as_base_slice()[d]).collect::<Vec<_>>();
                    let word = s.plan.encode(&coordinates);
                    claims
                        .ids
                        .iter()
                        .zip(&claims.values[claims.points.len()..])
                        .all(|(&j, x)| word[j] == x.as_base_slice()[d])
                });
                return good.then_some(tape.0);
            };
            tape.fields(9, &claims.values);
            let (sum, coeff) = claims.batch(&mut tape);
            value = sum;
            residual.add(&claims, &s.plan, &coeff);
            let mut gamma = Vec::new();
            for &poly in &proof.extensions[i].polys {
                tape.fields(10, &poly);
                let z = tape.draw(11, 1)[0];
                value = next(value, poly, z);
                gamma.push(z);
            }
            residual.fold_point(child.plan.k, &gamma);
            mix = eq(&gamma);
            points = child_points;
        }
        None
    }
}

fn combine(rows: &[&[F]], scales: &[E], k: usize) -> Vec<E> {
    let mut mixed = vec![E::zero(); k];
    const CHUNK: usize = 2048;
    mixed
        .par_chunks_mut(CHUNK)
        .enumerate()
        .for_each(|(block, out)| {
            let start = block * CHUNK;
            let inputs: Vec<_> = rows
                .iter()
                .map(|row| &row[start..start + out.len()])
                .collect();
            E::combine_base_rows(out, scales, &inputs);
        });
    mixed
}

fn combine_openings(
    openings: &[Opening],
    groups: &[Group],
    ids: &[usize],
    mix: &[E],
) -> Option<Vec<E>> {
    let mut result = vec![E::zero(); ids.len()];
    for (opening, group) in openings.iter().zip(groups) {
        let coeffs: Vec<_> = group.rows.iter().map(|&i| mix[i]).collect();
        for (v, x) in result.iter_mut().zip(opening.values(ids, &coeffs, true)?) {
            *v += x;
        }
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn implicit_point_matches_dense_weights_through_all_folds() {
        let mut rng = StdRng::seed_from_u64(123);
        for shape in [&[11, 8][..], &[18, 14, 10, 7][..]] {
            let point = (0..shape[0])
                .map(|_| E::random(&mut rng))
                .collect::<Vec<_>>();
            let table = eq(&point);
            let mut dense = Residual::new(&table);
            let mut lazy = Residual::at_point(&point);
            for dims in shape.windows(2) {
                let k = 1usize << dims[1];
                let gamma = (dims[1]..dims[0])
                    .map(|_| E::random(&mut rng))
                    .collect::<Vec<_>>();
                dense.fold(k, &gamma);
                lazy.fold_point(k, &gamma);
            }
            assert_eq!(dense.finish(), lazy.finish_point());
        }
    }

    #[test]
    fn mixed_slot_order_authenticates_each_physical_row() {
        let code = Code::fixture(false);
        let mut rng = StdRng::seed_from_u64(84);
        let messages: Vec<_> = (0..3)
            .map(|_| {
                (0..code.k())
                    .map(|_| F::random(&mut rng))
                    .collect::<Vec<_>>()
            })
            .collect();
        let rows: Vec<_> = messages.iter().map(Vec::as_slice).collect();
        // First tree contains table 2 before table 0. The middle table has
        // its own public-key commitment.
        let (ab, words) = code.commit(&[rows[2], rows[0]], true);
        let (c, last) = code.commit(&[rows[1]], true);
        let groups = [
            Group {
                root: ab.root,
                rows: vec![2, 0],
            },
            Group {
                root: c.root,
                rows: vec![1],
            },
        ];
        let point = vec![E::from_base(F::new(11)); code.k().ilog2() as usize];
        let targets: Vec<_> = rows
            .iter()
            .map(|row| E::dot_base(&eq(&point), row))
            .collect();
        let claim = Claim {
            seed: &[77; 64],
            groups: &groups,
            point: &point,
            targets: &targets,
        };
        let (proof, end) = code.prove(
            &claim,
            eq(&point),
            &rows,
            &[&words[1], &last[0], &words[0]],
            &[&ab, &c],
        );
        assert_eq!(code.verify(&claim, &proof), Some(end));
        let (streamed, end2) = code.prove(&claim, eq(&point), &rows, &[], &[&ab, &c]);
        assert_eq!(end, end2);
        let bytes = |p| bincode::serde::encode_to_vec(p, bincode::config::standard()).unwrap();
        assert_eq!(bytes(&proof), bytes(&streamed));
        let rebound = Claim {
            seed: &[55; 64],
            ..claim
        };
        assert!(code.verify(&rebound, &proof).is_none());
        let mut wrong = point.clone();
        wrong[0] += E::one();
        let changed = Claim {
            point: &wrong,
            ..claim
        };
        assert!(code.verify(&changed, &proof).is_none());
        let mut swapped = targets.clone();
        swapped.swap(0, 1);
        assert!(
            code.verify(
                &Claim {
                    targets: &swapped,
                    ..claim
                },
                &proof
            )
            .is_none()
        );
        let mut other = Code::fixture(false);
        other.0.tag.0[0] ^= 1;
        assert!(other.verify(&claim, &proof).is_none());
        for case in 0..12 {
            let mut bad = proof.clone();
            match case {
                0 => bad.base[0].symbols[0] += F::one(),
                1 => bad.base[1].path.aux_hashes[0].0[0] ^= 1,
                2 => bad.base.reverse(),
                3 => bad.answers[0] += E::one(),
                4 => bad.roots[0].0[0] ^= 1,
                5 => bad.extensions[0].opening.symbols[0] += F::one(),
                6 => bad.extensions[0].answers[0] += E::one(),
                7 => bad.extensions[0].polys[0][1] += E::one(),
                8 => bad.final_table[0] += E::one(),
                9 => bad.extensions.clear(),
                10 => bad.roots.clear(),
                _ => {
                    bad.base.pop();
                }
            }
            assert!(code.verify(&claim, &bad).is_none(), "accepted edit {case}");
        }
    }
}
