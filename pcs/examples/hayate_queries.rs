//! Opt-in comparison of the HayateQueryRefinementBounds schedules.
//! Single-table PCS openings, no changes to the registered verifier.
use algebra::{
    AbstractExtensionField, Field, Goldilocks as F, GoldilocksExtension4, GoldilocksExtension6,
};
use helper::Transcript;
use pcs::{utils::hash::Shake256Hash as H, whir::*};
use rand::{SeedableRng, rngs::StdRng};
use serde::Serialize;

fn fold<E: Field>(weights: &[E], challenges: &[E]) -> Result<Vec<E>, Error> {
    let mut values = weights.to_vec();
    for &z in challenges {
        let half = values.len() / 2;
        for i in 0..half {
            values[i] = values[2 * i] + z * (values[2 * i + 1] - values[2 * i]);
        }
        values.truncate(half);
    }
    Ok(values)
}

fn size(proof: &impl Serialize) -> usize {
    bincode::serde::encode_to_vec(proof, bincode::config::standard())
        .unwrap()
        .len()
}

fn compare<E: AbstractExtensionField<F> + Serialize>(
    blowup: usize,
    t: usize,
    u: usize,
    v: usize,
) -> Result<(), Error> {
    let mut plain = Parameters::<F, E>::with_first_folding(11, blowup, t, 0, 3, 6)?;
    let mut lift = LiftParameters::<F, E>::new(21, 3, blowup, t)?.with_unit_columns()?;
    assert_eq!(plain.folding_factors, [0, 3, 2]);
    assert_eq!(lift.inner.folding_factors, [0, 4, 4, 4]);
    assert_eq!(plain.domain_shifts, [0, 1, 1]);
    assert_eq!(lift.inner.domain_shifts, [0, 2, 2, 2]);
    let old_plain = plain.clone();
    let old_lift = lift.clone();
    plain.queries = vec![t, t, u];
    lift.inner.queries = vec![t, t, u, v];
    for (mode, p, l) in [("base", &old_plain, &old_lift), ("refined", &plain, &lift)] {
        assert_eq!(p.queries, l.inner.queries[..3]);
        assert_eq!(p.queries[..2], [t, t]);
        assert_eq!(p.blowup, l.inner.blowup);
        let mut rng = StdRng::seed_from_u64(470);
        let key: Vec<F> = (0..1 << 11).map(|_| F::random(&mut rng)).collect();
        let weights: Vec<E> = (0..key.len()).map(|_| E::random(&mut rng)).collect();
        let claims = [E::dot_base(&weights, &key)];
        let (roots, states) = commit_group::<F, E, H>(p, vec![key])?;
        let proof = prove_shared_multi_root::<F, E, H>(
            p,
            &mut Transcript::<E>::new(),
            &[&states[0]],
            weights.clone(),
            &claims,
        )?;
        let verify = |params| {
            verify_shared_multi_root::<F, E, H, _>(
                params,
                &mut Transcript::<E>::new(),
                &roots,
                &claims,
                &proof,
                |z| fold(&weights, z),
            )
        };
        verify(p)?;
        assert!(verify(if mode == "base" { &plain } else { &old_plain }).is_err());
        let table: Vec<F> = (0..1 << 21).map(|_| F::random(&mut rng)).collect();
        let row: Vec<E> = (0..1 << 18).map(|_| E::random(&mut rng)).collect();
        let targets = vec![
            table
                .chunks_exact(row.len())
                .map(|a| E::dot_base(&row, a))
                .collect::<Vec<_>>(),
        ];
        let (roots, states) = lift_commit_group::<F, E, H>(l, vec![table])?;
        let lp = lift_prove_multi_root::<F, E, H>(
            l,
            &mut Transcript::<E>::new(),
            &[&states[0]],
            row.clone(),
            &targets,
        )?;
        let verify = |params| {
            lift_verify_multi_root::<F, E, H, _>(
                params,
                &mut Transcript::<E>::new(),
                &roots,
                &targets,
                &lp,
                |z| fold(&row, z),
            )
        };
        verify(l)?;
        assert!(verify(if mode == "base" { &lift } else { &old_lift }).is_err());
        println!(
            "{},{},{},{},{},{},{},{},{}",
            E::D,
            blowup,
            mode,
            t,
            t,
            l.inner.queries[2],
            l.inner.queries[3],
            size(&proof),
            size(&lp)
        );
    }
    Ok(())
}

fn main() -> Result<(), Error> {
    println!("degree,blowup,schedule,q0,q1,q2,q3,key_bytes,lift_bytes");
    compare::<GoldilocksExtension4>(2, 278, 83, 52)?;
    compare::<GoldilocksExtension4>(4, 122, 63, 43)?;
    compare::<GoldilocksExtension4>(8, 82, 53, 39)?;
    compare::<GoldilocksExtension6>(2, 576, 171, 107)?;
    compare::<GoldilocksExtension6>(4, 254, 126, 86)?;
    compare::<GoldilocksExtension6>(8, 168, 105, 79)
}
