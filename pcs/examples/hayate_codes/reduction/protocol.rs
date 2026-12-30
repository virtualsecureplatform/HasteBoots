use super::*;

fn evaluate<T: Sync>(
    s: &Stage,
    message: &[T],
    points: &[Vec<E>],
    dot: fn(&[E], &[T]) -> E,
) -> Vec<E> {
    points
        .par_iter()
        .map(|p| {
            let w = eq(p);
            message
                .chunks_exact(s.plan.k)
                .map(|a| dot(&w, a))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>()
        .concat()
}

pub(super) fn prove(
    setup: &Setup,
    first: Oracle,
    message: &[F],
    weights: &Prepared<'_>,
    targets: &[E],
) -> Proof {
    let mut tape = Tape::start(setup, &first.tree.root, weights, targets);
    let mut oracle = first;
    let head = &setup.stages[0];
    let mut points = tape.points(head);
    let mut answers = evaluate(head, message, &points, E::dot_base);
    tape.fields(6, &answers);
    let mut rows = eq(&tape.draw(7, head.rows.ilog2() as usize));
    let mut a = fold_base(message, head.plan.k, &rows);
    let mut value = E::dot_ext(&rows, targets);
    let mut w = weights.values().to_vec();
    let mut polys = Vec::new();
    let mut proof = Proof {
        roots: vec![],
        rounds: vec![],
        final_table: vec![],
    };
    for pair in setup.stages.windows(2) {
        let (s, child) = (&pair[0], &pair[1]);
        let next_oracle = Oracle::extension(child, &a);
        let root = next_oracle.tree.root;
        proof.roots.push(root);
        tape.bind(8, root.as_ref());
        let next_points = tape.points(child);
        let next_answers = evaluate(child, &a, &next_points, E::dot_ext);
        tape.fields(6, &next_answers);
        let ids = tape.indices(s);
        let opening = oracle.open(&ids);
        let observed = opening
            .values(&ids, &rows, proof.rounds.is_empty())
            .unwrap();
        let claims = Claims::new(value, points, &answers, &rows, ids, observed);
        proof.rounds.push(Round {
            answers,
            polys,
            opening,
        });
        tape.fields(9, &claims.values);
        let (sum, coeff) = claims.batch(&mut tape);
        claims.materialize(&s.plan, &mut w, &coeff);
        value = sum;
        polys = Vec::new();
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
        rows = eq(&gamma);
        oracle = next_oracle;
        points = next_points;
        answers = next_answers;
    }
    debug_assert_eq!(E::dot_ext(&w, &a), value);
    let last = setup.stages.last().unwrap();
    tape.fields(12, &a);
    let ids = tape.indices(last);
    proof.rounds.push(Round {
        answers,
        polys,
        opening: oracle.open(&ids),
    });
    proof.final_table = a;
    proof
}

pub(super) fn verify(
    setup: &Setup,
    root: &Digest512,
    weights: &Prepared<'_>,
    targets: &[E],
    proof: &Proof,
) -> bool {
    let head = &setup.stages[0];
    let last = setup.stages.last().unwrap();
    if targets.len() != head.rows
        || weights.values().len() != head.plan.k
        || proof.rounds.len() != setup.stages.len()
        || proof.roots.len() != setup.stages.len() - 1
        || proof.final_table.len() != last.plan.k
    {
        return false;
    }
    for (i, (s, r)) in setup.stages.iter().zip(&proof.rounds).enumerate() {
        if r.answers.len() != s.rows * s.samples
            || r.polys.len() != if i == 0 { 0 } else { s.rows.ilog2() as usize }
        {
            return false;
        }
    }
    let mut tape = Tape::start(setup, root, weights, targets);
    let mut points = tape.points(head);
    tape.fields(6, &proof.rounds[0].answers);
    let mut rows = eq(&tape.draw(7, head.rows.ilog2() as usize));
    let mut value = E::dot_ext(&rows, targets);
    let mut residual = Residual::new(weights.values());
    let mut current = root;
    for (i, (s, r)) in setup.stages.iter().zip(&proof.rounds).enumerate() {
        let child = setup.stages.get(i + 1);
        let next_points = if let Some(child) = child {
            tape.bind(8, proof.roots[i].as_ref());
            let pts = tape.points(child);
            tape.fields(6, &proof.rounds[i + 1].answers);
            pts
        } else {
            tape.fields(12, &proof.final_table);
            vec![]
        };
        let ids = tape.indices(s);
        if !r.opening.authenticate(s, current, &ids, i == 0) {
            return false;
        }
        let Some(observed) = r.opening.values(&ids, &rows, i == 0) else {
            return false;
        };
        let claims = Claims::new(value, points, &r.answers, &rows, ids, observed);
        let Some(child) = child else {
            let a = &proof.final_table;
            if E::dot_ext(&residual.finish(), a) != claims.value {
                return false;
            }
            for (p, &v) in claims.points.iter().zip(&claims.values) {
                if E::dot_ext(&eq(p), a) != v {
                    return false;
                }
            }
            return (0..E::D).all(|d| {
                let coords = a.iter().map(|x| x.as_base_slice()[d]).collect::<Vec<_>>();
                let code = s.plan.encode(&coords);
                claims
                    .ids
                    .iter()
                    .zip(&claims.values[claims.points.len()..])
                    .all(|(&j, x)| code[j] == x.as_base_slice()[d])
            });
        };
        tape.fields(9, &claims.values);
        let (sum, coeff) = claims.batch(&mut tape);
        value = sum;
        residual.add(&claims, &s.plan, &coeff);
        let mut gamma = Vec::new();
        for &poly in &proof.rounds[i + 1].polys {
            tape.fields(10, &poly);
            let z = tape.draw(11, 1)[0];
            value = next(value, poly, z);
            gamma.push(z);
        }
        residual.fold(child.plan.k, &gamma);
        rows = eq(&gamma);
        points = next_points;
        current = &proof.roots[i];
    }
    false
}
