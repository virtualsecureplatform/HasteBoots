//! Multiplicative lookup checks on public tables and submitted layer messages.
//!
//! Query in request order. The verifier needs the compressed tuple table for
//! the grand product, but never uses the inverse table needed by LogUp.
use super::super::super::{Config, tuple_draw};
use super::{CubicPoly, LayerProof, Request, VirtualLinear, bridge, eq_scalar, pow_ef};
use algebra::matrix_weighted::ShapeError;
use algebra::{AbstractExtensionField, Field, PrimeField};
use helper::{FiatShamirTranscript, Transcript};
use serde::Serialize;

pub(super) struct Coin<EF> {
    pub(super) powers: Vec<EF>,
    pub(super) r: EF,
}

pub(super) fn correct_total(multiplicities: &[u32], size: u64) -> bool {
    let mut i = 0;
    let mut total = 0u64;
    while i < multiplicities.len() {
        let m = multiplicities[i] as u64;
        if total > u64::MAX - m {
            return false;
        }
        total += m;
        i += 1;
    }
    total == size
}

fn product<EF: Field>(table: &[EF], r: EF, mult: &[u32]) -> EF {
    let mut value = EF::one();
    let mut i = 0;
    while i < mult.len() {
        if mult[i] != 0 {
            value = value * pow_ef(r + table[i], mult[i] as u64);
        }
        i += 1;
    }
    value
}

fn repeated_products<F: PrimeField, EF: AbstractExtensionField<F> + Serialize>(
    child: &mut Transcript<EF>,
    i: usize,
    config: &Config<F>,
    mult: &[u32],
    top: &[[EF; 2]],
    mut out: Vec<(usize, Coin<EF>)>,
) -> Result<Vec<(usize, Coin<EF>)>, ()> {
    let mut j = 0;
    while j < config.repetitions() {
        let (powers, table, r) = tuple_draw(child, config.num_columns(), config.table());
        let [left, right] = top[out.len()];
        if left * right != product(&table, r, mult) {
            return Err(());
        }
        out.push((i, Coin { powers, r }));
        j += 1;
    }
    Ok(out)
}

pub(super) fn top_products<F: PrimeField, EF: AbstractExtensionField<F> + Serialize>(
    child: &mut Transcript<EF>,
    requests: &[Request<F>],
    multiplicities: &[Vec<u32>],
    top: &[[EF; 2]],
) -> Result<Vec<(usize, Coin<EF>)>, ()> {
    let mut out = Vec::with_capacity(top.len());
    let mut i = 0;
    while i < requests.len() {
        child.append_message(b"shared lookup challenge request", &i);
        out = repeated_products(child, i, &requests[i].config, &multiplicities[i], top, out)?;
        i += 1;
    }
    Ok(out)
}

pub(super) fn correct_totals<F: PrimeField>(
    requests: &[Request<F>],
    multiplicities: &[Vec<u32>],
    size: u64,
) -> bool {
    if requests.len() != multiplicities.len() {
        return false;
    }
    let mut i = 0;
    while i < requests.len() {
        if requests[i].config.table().len() != multiplicities[i].len()
            || !correct_total(&multiplicities[i], size)
        {
            return false;
        }
        i += 1;
    }
    true
}

// Project each source once, including both padding checks, before looking
// up slots in the terminal equations. Only zero-variable sources need a map.
pub(super) fn project_sources<F: Field, EF: AbstractExtensionField<F>>(
    width: usize,
    values: &[Vec<F>],
) -> Result<Vec<EF>, ShapeError> {
    let mut out = Vec::with_capacity(values.len());
    for v in values {
        out.push(bridge::element::<F, EF>(width, v)?);
    }
    Ok(out)
}

// Post-matrices only occur when all coordinates are lane coordinates.
// Otherwise the proof's exact submitted rows are the terminal inputs.
pub(super) fn project_terminal<F: Field, EF: AbstractExtensionField<F>>(
    pulled: &bridge::Query<F>,
    width: usize,
    values: &[Vec<F>],
) -> Result<Vec<EF>, ShapeError> {
    if pulled.post_matrix.is_none() {
        project_sources(width, values)
    } else {
        let mut rows = Vec::with_capacity(values.len());
        for value in values {
            rows.push(pulled.apply(value, width)?);
        }
        project_sources(width, &rows)
    }
}

fn direct_value<EF: Field>(slots: &[usize], powers: &[EF], values: &[EF]) -> EF {
    let mut sum = EF::zero();
    let mut i = 0;
    while i < slots.len() {
        sum = sum + powers[i] * values[slots[i]];
        i += 1;
    }
    sum
}

fn affine_value<F: Field, EF: AbstractExtensionField<F>>(
    form: &VirtualLinear<F>,
    values: &[EF],
) -> EF {
    let mut sum = EF::from_base(form.constant);
    let mut i = 0;
    while i < form.terms.len() {
        let (coeff, slot) = form.terms[i];
        sum = sum + EF::from_base(coeff) * values[slot];
        i += 1;
    }
    sum
}

fn leaf_value<F: Field, EF: AbstractExtensionField<F>>(
    slots: &[usize],
    forms: &[Option<VirtualLinear<F>>],
    request: usize,
    powers: &[EF],
    values: &[EF],
) -> EF {
    if request < forms.len() {
        if let Some(form) = &forms[request] {
            return powers[0] * affine_value(form, values);
        }
    }
    direct_value(slots, powers, values)
}

pub(super) fn terminal<F: Field, EF: AbstractExtensionField<F>>(
    requests: &[Request<F>],
    forms: &[Option<VirtualLinear<F>>],
    challenges: &[(usize, Coin<EF>)],
    claims: &[EF],
    values: &[EF],
) -> bool {
    if claims.len() != challenges.len() {
        return false;
    }
    let mut i = 0;
    while i < challenges.len() {
        let (j, c) = &challenges[i];
        let slots = &requests[*j].source_slots;
        if slots.len() != c.powers.len() {
            return false;
        }
        let value = leaf_value(slots, forms, *j, &c.powers, values);
        if claims[i] != c.r + value {
            return false;
        }
        i += 1;
    }
    true
}

fn interpolate<EF: Field>(values: &[[EF; 2]], mu: EF) -> Vec<EF> {
    let complement = EF::one() - mu;
    let mut next = Vec::with_capacity(values.len());
    let mut i = 0;
    while i < values.len() {
        let [left, right] = values[i];
        next.push(complement * left + mu * right);
        i += 1;
    }
    next
}

fn coordinate<EF: Field>(mu: EF, rhos: &[EF]) -> Vec<EF> {
    let mut point = Vec::with_capacity(rhos.len() + 1);
    point.push(mu);
    let mut i = 0;
    while i < rhos.len() {
        point.push(rhos[i]);
        i += 1;
    }
    point
}

pub(super) fn begin_tree<EF: Field + Serialize>(
    child: &mut Transcript<EF>,
    top: &[[EF; 2]],
) -> (Vec<EF>, Vec<EF>) {
    child.append_message(b"Mult-GKR top evals v1", &top);
    let mu = child.get_challenge(b"Mult-GKR layer fold mu");
    (coordinate(mu, &[]), interpolate(top, mu))
}

fn combine_values<EF: Field>(claims: &[EF], alpha: EF) -> (Vec<EF>, EF) {
    let mut alphas = Vec::with_capacity(claims.len());
    let mut power = EF::one();
    let mut claim = EF::zero();
    let mut i = 0;
    while i < claims.len() {
        alphas.push(power);
        claim = claim + power * claims[i];
        power = power * alpha;
        i += 1;
    }
    (alphas, claim)
}

fn combine_products<EF: Field>(alphas: &[EF], children: &[[EF; 2]]) -> EF {
    let mut claim = EF::zero();
    let mut i = 0;
    while i < children.len() {
        let [left, right] = children[i];
        claim = claim + alphas[i] * (left * right);
        i += 1;
    }
    claim
}

fn equality<EF: Field>(point: &[EF], rhos: &[EF]) -> EF {
    let mut eq = EF::one();
    let mut i = 0;
    while i < rhos.len() {
        eq = eq * eq_scalar(point[i], rhos[i]);
        i += 1;
    }
    eq
}

pub(super) enum LayerError {
    Shape,
    Recurrence,
    Terminal,
}

impl LayerError {
    pub(super) fn message(self) -> &'static str {
        match self {
            Self::Shape => "mult-gkr layer proof shape mismatch",
            Self::Recurrence => "mult-gkr layer sumcheck recurrence failed",
            Self::Terminal => "mult-gkr layer terminal sumcheck check failed",
        }
    }
}

fn cubic_rounds<EF: Field + Serialize>(
    child: &mut Transcript<EF>,
    layer: usize,
    polys: &[CubicPoly<EF>],
    mut claim: EF,
) -> Result<(Vec<EF>, EF), LayerError> {
    let mut rhos = Vec::with_capacity(layer);
    let mut round = 0;
    while round < polys.len() {
        let poly = &polys[round];
        if poly.boolean_sum() != claim {
            return Err(LayerError::Recurrence);
        }
        child.append_message(
            b"Mult-GKR sumcheck poly v1",
            &(layer as u64, round as u64, poly),
        );
        let rho = child.get_challenge(b"Mult-GKR sumcheck rho");
        claim = poly.eval(rho);
        rhos.push(rho);
        round += 1;
    }
    Ok((rhos, claim))
}

fn transition<EF: Field + Serialize>(
    child: &mut Transcript<EF>,
    idx: usize,
    proof: &LayerProof<EF>,
    point: &[EF],
    claims: &[EF],
    masks: Option<(EF, &[EF], &[EF])>,
) -> Result<(Vec<EF>, Vec<EF>, Vec<EF>), LayerError> {
    let layer = idx + 1;
    if proof.sumcheck.len() != layer
        || point.len() != layer
        || proof.child_evals.len() != claims.len()
    {
        return Err(LayerError::Shape);
    }
    let alpha = child.get_challenge(b"Mult-GKR layer batch alpha");
    let (alphas, mut claim) = combine_values(claims, alpha);
    if let Some((z, sums, _)) = masks {
        claim = claim + z * sums[idx];
    }
    let (rhos, last) = cubic_rounds(child, layer, &proof.sumcheck, claim)?;
    let mut expected = equality(point, &rhos) * combine_products(&alphas, &proof.child_evals);
    if let Some((z, _, evals)) = masks {
        expected = expected + z * evals[idx];
    }
    if expected != last {
        return Err(LayerError::Terminal);
    }
    child.append_message(
        b"Mult-GKR child evals v1",
        &(layer as u64, &proof.child_evals),
    );
    let mu = child.get_challenge(b"Mult-GKR layer fold mu");
    Ok((
        coordinate(mu, &rhos),
        interpolate(&proof.child_evals, mu),
        rhos,
    ))
}

pub(super) fn verify_layers<EF: Field + Serialize>(
    child: &mut Transcript<EF>,
    layers: &[LayerProof<EF>],
    start: (Vec<EF>, Vec<EF>),
    masks: Option<(EF, &[EF], &[EF])>,
) -> Result<(Vec<Vec<EF>>, Vec<EF>, Vec<EF>), LayerError> {
    let (mut point, mut claims) = start;
    let mut all_rhos = Vec::with_capacity(layers.len());
    let mut idx = 0;
    while idx < layers.len() {
        let (next_point, next_claims, rhos) =
            transition(child, idx, &layers[idx], &point, &claims, masks)?;
        point = next_point;
        claims = next_claims;
        all_rhos.push(rhos);
        idx += 1;
    }
    Ok((all_rhos, point, claims))
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks as F, GoldilocksExtension6 as E};
    use num_traits::{One, Zero};

    fn fresh() -> Transcript<E> {
        Transcript::<E>::new_direct_extension::<F>()
    }

    #[test]
    fn terminal_direct_affine_and_padding() {
        let rows: Vec<_> = (0..25)
            .map(|j| {
                (0..8)
                    .map(|i| {
                        if i < 6 {
                            F::new(7 * j + i + 1)
                        } else {
                            F::zero()
                        }
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        let values = project_sources::<F, E>(8, &rows).unwrap();
        let a = E::from_base(F::new(13));
        let r = E::from_base(F::new(3));
        let mut requests = vec![];
        let mut forms = vec![];
        let mut coins = vec![];
        let mut claims = vec![];
        for i in 0..18 {
            let affine = i % 9 == 8;
            let slots = if affine { vec![i] } else { vec![i, i + 2, i] };
            let form = affine.then(|| VirtualLinear {
                constant: F::new(1020),
                terms: vec![
                    (-F::one(), i - 4),
                    (-F::one(), i - 3),
                    (-F::one(), i - 2),
                    (-F::one(), i - 1),
                    (F::one(), i + 1),
                ],
            });
            let powers: Vec<_> = (0..slots.len())
                .scan(E::one(), |p, _| {
                    let v = *p;
                    *p *= a;
                    Some(v)
                })
                .collect();
            let original = |j: usize| bridge::element::<F, E>(8, &rows[j]).unwrap();
            let expected = if let Some(f) = &form {
                powers[0]
                    * f.terms
                        .iter()
                        .fold(E::from_base(f.constant), |lin, &(c, s)| {
                            lin + E::from_base(c) * original(s)
                        })
            } else {
                slots
                    .iter()
                    .zip(&powers)
                    .fold(E::zero(), |sum, (&s, &c)| sum + c * original(s))
            };
            claims.push(r + expected);
            coins.push((i, Coin { powers, r }));
            forms.push(form);
            requests.push(Request {
                config: Config::new(1024, vec![vec![F::zero(); slots.len()]], 1).unwrap(),
                source_slots: slots,
            });
        }
        assert!(terminal(&requests, &forms, &coins, &claims, &values));
        assert!(!terminal(&requests, &[], &coins, &claims, &values));
        for i in 0..claims.len() {
            let mut changed = claims.clone();
            changed[i] += E::one();
            assert!(!terminal(&requests, &forms, &coins, &changed, &values));
        }
        for i in [6, 7] {
            let mut bad = rows.clone();
            bad[24][i] = F::one();
            assert!(project_sources::<F, E>(8, &bad).is_err());
        }
    }

    #[test]
    fn constant_tree_and_transcript() {
        // An independently generated constant tree has degree-one sumchecks.
        // Its first and last leaves are known without invoking the prover.
        for depth in [1usize, 5, 10] {
            let n = 1usize << depth;
            let requests: Vec<_> = (0..3)
                .map(|i| Request {
                    config: Config::new(n, vec![vec![F::zero()], vec![F::one()]], 1).unwrap(),
                    source_slots: vec![i],
                })
                .collect();
            let mults = vec![vec![n as u32, 0], vec![0, n as u32], vec![n as u32, 0]];
            assert!(correct_totals(&requests, &mults, n as u64));
            assert!(!correct_totals(&requests, &mults, n as u64 + 1));
            assert!(!correct_totals(&requests, &mults[..2], n as u64));
            let mut short = mults.clone();
            short[2].pop();
            assert!(!correct_totals(&requests, &short, n as u64));

            let mut reference = fresh();
            let mut leaves = Vec::new();
            let mut top = Vec::new();
            for (i, request) in requests.iter().enumerate() {
                reference.append_message(b"shared lookup challenge request", &i);
                let (_, _, r) = tuple_draw(&mut reference, 1, request.config.table());
                let value = if i == 1 { r + E::one() } else { r };
                leaves.push(value);
                let half = (0..n / 2).fold(E::one(), |x, _| x * value);
                top.push([half, half]);
            }
            reference.append_message(b"Mult-GKR top evals v1", &top);
            let mut point = vec![reference.get_challenge(b"Mult-GKR layer fold mu")];
            let mut all = Vec::new();
            let mut layers = Vec::new();
            for layer in 1..depth {
                let alpha = reference.get_challenge(b"Mult-GKR layer batch alpha");
                let mut child_evals = Vec::new();
                let mut power = E::one();
                let mut claim = E::zero();
                for &leaf in &leaves {
                    let value = (0..(n >> (layer + 1))).fold(E::one(), |x, _| x * leaf);
                    child_evals.push([value, value]);
                    claim += power * (value * value);
                    power *= alpha;
                }
                let mut sumcheck = Vec::new();
                let mut rhos = Vec::new();
                for (round, &p) in point.iter().enumerate() {
                    let poly = CubicPoly {
                        c0: claim * (E::one() - p),
                        c1: claim * (p + p - E::one()),
                        c2: E::zero(),
                        c3: E::zero(),
                    };
                    reference.append_message(
                        b"Mult-GKR sumcheck poly v1",
                        &(layer as u64, round as u64, &poly),
                    );
                    let rho = reference.get_challenge(b"Mult-GKR sumcheck rho");
                    claim *= p * rho + (E::one() - p) * (E::one() - rho);
                    sumcheck.push(poly);
                    rhos.push(rho);
                }
                reference.append_message(b"Mult-GKR child evals v1", &(layer as u64, &child_evals));
                let mu = reference.get_challenge(b"Mult-GKR layer fold mu");
                point = std::iter::once(mu).chain(rhos.iter().copied()).collect();
                all.push(rhos);
                layers.push(LayerProof {
                    sumcheck,
                    child_evals,
                });
            }
            let mut src = fresh();
            let tickets = top_products(&mut src, &requests, &mults, &top).unwrap();
            assert_eq!(tickets.len(), requests.len());
            let first = begin_tree(&mut src, &top);
            let actual = verify_layers(&mut src, &layers, first, None).ok().unwrap();
            assert_eq!(actual, (all, point, leaves));
            assert_eq!(src.get_challenge(b"next"), reference.get_challenge(b"next"));

            let mut bad = top.clone();
            bad[2][0] += E::one();
            assert!(top_products(&mut fresh(), &requests, &mults, &bad).is_err());
            if depth > 1 {
                let check = |layers: &[LayerProof<E>]| {
                    let mut transcript = fresh();
                    top_products(&mut transcript, &requests, &mults, &top).unwrap();
                    let initial = begin_tree(&mut transcript, &top);
                    verify_layers(&mut transcript, layers, initial, None)
                };
                let mut proof = layers.clone();
                proof[0].child_evals[0][0] += E::one();
                assert!(matches!(check(&proof), Err(LayerError::Terminal)));
                let mut proof = layers.clone();
                proof.last_mut().unwrap().sumcheck[0].c0 += E::one();
                assert!(matches!(check(&proof), Err(LayerError::Recurrence)));
                layers[0].sumcheck.clear();
                assert!(matches!(check(&layers), Err(LayerError::Shape)));
            }
        }
    }

    #[test]
    fn registration_preserves_order_contexts_and_repetitions() {
        use super::super::{CanonicalVerifierOracle, bind, preflight};
        use pcs::{
            matrix_weighted::{Commitment, whir::Parameters},
            utils::hash::{Digest512, Shake256Hash},
        };

        let roots: Vec<_> = (1..=25)
            .map(|b| Commitment {
                root: Digest512([b; 64]),
            })
            .collect();
        for (words, jobs) in [(8, 13), (18, 18)] {
            let pp = Parameters::<F, E>::new(words, 8, 2, 6).unwrap();
            let helper = Parameters::<F, E>::new(words + 3, 8, 2, 6).unwrap();
            let sources: Vec<_> = roots
                .iter()
                .map(|commitment| CanonicalVerifierOracle {
                    parameters: &pp,
                    commitment,
                })
                .collect();
            let mut requests: Vec<_> = (0..jobs)
                .map(|i| {
                    let source_slots = match i % 3 {
                        0 => vec![i],
                        1 => vec![24 - i, i],
                        _ => vec![i, 0, i],
                    };
                    Request {
                        config: Config::new(
                            1 << words,
                            vec![vec![F::zero(); source_slots.len()]],
                            1 + i % 3,
                        )
                        .unwrap(),
                        source_slots,
                    }
                })
                .collect();
            let fresh = || Transcript::<F>::new_classical(&[34; 64]);
            let registered = |requests: &[Request<F>]| {
                let mut transcript = fresh();
                let result = preflight::<F, E, Shake256Hash, _>(
                    &mut transcript,
                    &helper,
                    &sources,
                    requests,
                );
                (result, transcript.get_challenge(b"after registration"))
            };
            let (dimensions, actual) = registered(&requests);
            let mut original = fresh();
            original.append_message(
                b"canonical mult-gkr extension lookups v1",
                &requests.as_slice(),
            );
            let mut count = 0;
            for r in &requests {
                let local: Vec<_> = r
                    .source_slots
                    .iter()
                    .map(|&i| CanonicalVerifierOracle {
                        parameters: sources[i].parameters,
                        commitment: sources[i].commitment,
                    })
                    .collect();
                let geometry =
                    bind::<F, E, Shake256Hash, _>(&mut original, &r.config, &helper, &local)
                        .unwrap();
                assert_eq!(geometry, (words + 3, 8));
                count += r.config.repetitions();
            }
            assert_eq!(dimensions.unwrap(), (words + 3, 8, count));
            assert_eq!(actual, original.get_challenge(b"after registration"));
            requests.swap(0, 1);
            assert_ne!(actual, registered(&requests).1);
            requests[0].source_slots[0] = sources.len();
            assert!(registered(&requests).0.is_err());
            assert!(registered(&[]).0.is_err());
            requests[0].source_slots[0] = 0;
            requests[0].source_slots.pop();
            assert!(registered(&requests).0.is_err());
            requests[0] = Request {
                config: Config::new(1, vec![vec![F::zero()]], usize::MAX).unwrap(),
                source_slots: vec![0],
            };
            assert!(registered(&requests).0.is_err());
        }
    }
}
