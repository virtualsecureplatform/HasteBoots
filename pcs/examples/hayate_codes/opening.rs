//! Interactive experiment for the first and last round in Appendix E.3,
//! with the one-batch variant in E.4. Both parties share a trusted Plan.
//! The verifier receives the entire final table. No Fiat-Shamir transform.
use super::*;
use algebra::AbstractExtensionField;
use pcs::utils::{hash::Digest512, merkle_tree::MerkleMultiProof};
use rand::Rng;

type E = GoldilocksExtension6;
const ROWS: usize = 8;
const OOD: usize = 6;
const DRAWS: usize = 210;

fn column(i: usize, values: &[F; ROWS]) -> Digest512 {
    let mut h = H::new();
    h.update_hash_value(b"Hayate/experimental-eight-rows/v1");
    h.update_hash_value(&(i as u64).to_le_bytes());
    for &x in values {
        h.update_hash_value(&x.value().to_le_bytes());
    }
    h.output_reset()
}

fn eq(point: &[E]) -> Vec<E> {
    let mut w = vec![E::one()];
    for &z in point {
        let n = w.len();
        w.resize(2 * n, E::zero());
        for i in 0..n {
            w[i + n] = w[i] * z;
            w[i] = w[i] - w[i + n];
        }
    }
    w
}

fn dot(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::zero(), |acc, (&x, &y)| acc + x * y)
}

struct Coins {
    samples: [Vec<E>; OOD],
    rows: [E; 3],
    query: Vec<usize>,
}

struct Claim {
    root: Digest512,
    point: Vec<E>,
    row_point: [E; 3],
    value: E,
}

struct Messages {
    samples: [[E; ROWS]; OOD],
    evaluations: [E; ROWS],
    table: Vec<E>,
    columns: Vec<[F; ROWS]>,
    path: MerkleMultiProof<Digest512>,
}

fn verify(plan: &Plan, claim: &Claim, coins: &Coins, msg: &Messages) -> bool {
    if msg.table.len() != plan.k || msg.columns.len() != coins.query.len() {
        return false;
    }
    if dot(&eq(&claim.row_point), &msg.evaluations) != claim.value {
        return false;
    }
    let fold = eq(&coins.rows);
    if dot(&eq(&claim.point), &msg.table) != dot(&fold, &msg.evaluations) {
        return false;
    }
    for (p, answers) in coins.samples.iter().zip(&msg.samples) {
        if dot(&eq(p), &msg.table) != dot(&fold, answers) {
            return false;
        }
    }
    let hashes = coins
        .query
        .iter()
        .zip(&msg.columns)
        .map(|(&i, x)| column(i, x))
        .collect::<Vec<_>>();
    if !MerkleTree::<H>::check_multi(
        &claim.root,
        plan.n.ilog2() as usize,
        &coins.query,
        &hashes,
        &msg.path,
    ) {
        return false;
    }
    // A base-field linear encoder extends componentwise to degree six.
    // Check all sampled coordinates of the folded codeword.
    let expect: Vec<E> = msg.columns.iter().map(|x| E::dot_base(&fold, x)).collect();
    for d in 0..6 {
        let part = msg
            .table
            .iter()
            .map(|x| x.as_base_slice()[d])
            .collect::<Vec<_>>();
        let word = plan.encode(&part);
        if coins
            .query
            .iter()
            .zip(&expect)
            .any(|(&i, x)| word[i] != x.as_base_slice()[d])
        {
            return false;
        }
    }
    true
}

fn experiment(plan: &Plan) -> (Claim, Coins, Messages) {
    let mut prover = StdRng::seed_from_u64(171);
    let mut verifier = StdRng::seed_from_u64(313);
    let m: Vec<Vec<F>> = (0..ROWS)
        .map(|_| (0..plan.k).map(|_| F::random(&mut prover)).collect())
        .collect();
    let words = m.iter().map(|row| plan.encode(row)).collect::<Vec<_>>();
    let values = |i| std::array::from_fn(|j| words[j][i]);
    let leaves: Vec<_> = (0..plan.n)
        .into_par_iter()
        .map(|i| column(i, &values(i)))
        .collect();
    let mut tree = MerkleTree::<H>::new();
    tree.generate(&leaves);

    let mut point = || {
        (0..plan.k.ilog2())
            .map(|_| E::random(&mut verifier))
            .collect::<Vec<_>>()
    };
    let samples = std::array::from_fn(|_| point());
    let respond = |p: &Vec<E>| {
        let w = eq(p);
        std::array::from_fn(|j| E::dot_base(&w, &m[j]))
    };
    let answers = samples.each_ref().map(respond);
    let point = point();
    let row_point = std::array::from_fn(|_| E::random(&mut verifier));
    let evaluations = respond(&point);
    let claim = Claim {
        root: tree.root,
        point,
        row_point,
        value: dot(&eq(&row_point), &evaluations),
    };

    // Empty prover messages between binary challenges.
    let rows = std::array::from_fn(|_| E::random(&mut verifier));
    let fold = eq(&rows);
    let table = (0..plan.k)
        .map(|j| {
            let x: [F; ROWS] = std::array::from_fn(|i| m[i][j]);
            E::dot_base(&fold, &x)
        })
        .collect::<Vec<_>>();

    // Draw with replacement *after* sending the final table.
    let mut query: Vec<usize> = (0..DRAWS)
        .map(|_| verifier.random_range(0..plan.n))
        .collect();
    query.sort_unstable();
    query.dedup();
    let columns = query.iter().copied().map(values).collect();
    let path = tree.query_multi(&query);
    (
        claim,
        Coins {
            samples,
            rows,
            query,
        },
        Messages {
            samples: answers,
            evaluations,
            table,
            columns,
            path,
        },
    )
}

pub(super) fn run(bits: usize) {
    assert!(matches!(bits, 11 | 18));
    let plan = Plan::new(
        1 << bits,
        4,
        Variant::Projected { width: 8 },
        &mut StdRng::seed_from_u64(470),
    );
    let start = Instant::now();
    let (claim, coins, msg) = experiment(&plan);
    let interaction = start.elapsed();
    let start = Instant::now();
    assert!(verify(&plan, &claim, &coins, &msg));
    let Variant::Projected { width } = plan.kind else {
        unreachable!()
    };
    println!(
        "interactive k={} n={} width={} degree={} folds={} ood={} draws={} distinct={} siblings={} final_elements={} interaction_ms={} verification_ms={}",
        plan.k,
        plan.n,
        width,
        E::D,
        coins.rows.len(),
        msg.samples.len(),
        DRAWS,
        coins.query.len(),
        msg.path.aux_hashes.len(),
        msg.table.len(),
        interaction.as_millis(),
        start.elapsed().as_millis()
    );
}

#[test]
fn check_opening_and_rejections() {
    let mut rng = StdRng::seed_from_u64(4);
    let mut plan = Plan::new(2048, 4, Variant::Projected { width: 8 }, &mut rng);
    let (mut claim, coins, mut msg) = experiment(&plan);
    assert!(verify(&plan, &claim, &coins, &msg));
    macro_rules! change {
        ($x:expr,$one:expr) => {{
            $x += $one;
            assert!(!verify(&plan, &claim, &coins, &msg));
            $x -= $one;
        }};
    }
    change!(claim.value, E::one());
    change!(msg.evaluations[3], E::one());
    change!(msg.samples[5][2], E::one());
    change!(msg.table[0], E::one());
    change!(msg.columns[0][7], F::one());
    change!(plan.weights[coins.query[0] * 7], F::one());
    msg.path.aux_hashes.pop();
    assert!(!verify(&plan, &claim, &coins, &msg));
    msg.columns.pop();
    assert!(!verify(&plan, &claim, &coins, &msg));
}
