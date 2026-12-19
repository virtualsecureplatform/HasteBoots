use super::*;
use crate::v13::fold::GkrWriter;
use crate::v13::{fold, gate::draw_tables};
use algebra::{AbstractExtensionField, Field, Goldilocks as F, GoldilocksExtension4 as K};
use num_traits::{Inv, One, Zero};

const ONE: Cell = [1, 0, 0, 0];

fn k(x: Cell) -> K {
    K::from_base_fn(|i| F::new(x[i]))
}

fn scalar(x: u64) -> K {
    K::from(F::new(x))
}

fn pad(aux: &Auxiliary, pos: usize) -> K {
    k(aux[pos..pos + 4].try_into().unwrap())
}

fn unmask(aux: &Auxiliary, pos: usize, row: Row) -> [K; 4] {
    std::array::from_fn(|i| k(row[i]) - pad(aux, pos + 4 * i))
}

fn horner(row: Row, x: K) -> K {
    row.into_iter().rev().fold(K::zero(), |a, b| a * x + k(b))
}

fn eq(a: &[K], b: &[K]) -> K {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(K::one(), |v, (&x, &y)| {
        v * (x * y + (K::one() - x) * (K::one() - y))
    })
}

fn mask(aux: &Auxiliary, pos: usize, point: &[K]) -> K {
    let mut result = pad(aux, pos);
    for (i, &x) in point.iter().enumerate() {
        let mut y = x;
        for j in 0..3 {
            result += y * pad(aux, pos + 4 + 12 * i + 4 * j);
            y *= x;
        }
    }
    result
}

fn cross(rows: &[[K; 4]], alpha: K) -> K {
    let mut sum = K::zero();
    let mut w = K::one();
    for &[a, b, c, d] in rows {
        sum += w * (a * d + b * c);
        w *= alpha;
        sum += w * c * d;
        w *= alpha;
    }
    sum
}

fn secret() -> Box<Auxiliary> {
    (0..32768u64)
        .map(|x| x.wrapping_mul(17476140700891758301))
        .collect::<Vec<_>>()
        .into_boxed_slice()
        .try_into()
        .unwrap()
}

struct Short;
impl LookupTrace for Short {
    fn delta(&self, _: usize, _: usize, _: usize) -> u64 {
        unreachable!()
    }
    fn mask(&self, i: usize) -> u64 {
        match i {
            0 => 0,
            1 => 0xffff_ffff_0000_0000,
            2 => 0xffff_fffe_ffff_ffff,
            _ => (i as u64).wrapping_mul(0x517c_c1b7_2722_0a95),
        }
    }
}

// Construct the full (duplicated) tree directly from the switching
// comparison tuples. This reference does not use bins or suffix tables.
fn reference(slot: usize, y: K, z: K, depth: usize) -> Vec<Vec<(K, K)>> {
    let mut leaves = Vec::new();
    for i in 0..2 << depth {
        let word = Short.mask(i % (1 << depth));
        let borrow = |l| {
            let m = 1u64 << (5 * l);
            scalar((word % m > 0xffff_ffff_0000_0000u64 % m) as u64)
        };
        let digit = scalar((word >> (5 * slot)) & 31);
        let q = match slot {
            0 => z + digit + y * borrow(1),
            12 => z + digit + y * borrow(12),
            _ => z + digit + y * borrow(slot) + y * y * borrow(slot + 1),
        };
        leaves.push((K::one(), q));
    }
    let mut levels = vec![leaves];
    for i in 0..depth {
        let parent = levels[i]
            .chunks_exact(2)
            .map(|r| {
                let ((a, c), (b, d)) = (r[0], r[1]);
                (a * d + b * c, c * d)
            })
            .collect();
        levels.push(parent);
    }
    levels.reverse();
    levels
}

fn halves(table: &[(K, K)], point: &[K]) -> [K; 4] {
    let mut out = [K::zero(); 4];
    for (i, row) in table.chunks_exact(2).enumerate() {
        let mut w = K::one();
        for (j, &x) in point.iter().enumerate() {
            w *= if i & (1 << j) != 0 { x } else { K::one() - x };
        }
        for h in 0..2 {
            out[h] += w * row[h].0;
            out[2 + h] += w * row[h].1;
        }
    }
    out
}

fn group(rotation: bool, slot: usize) -> usize {
    if rotation {
        match slot % 9 {
            0..=3 => 0,
            4..=7 => 1,
            _ => 2,
        }
    } else {
        match slot {
            0 => 0,
            1..=5 => 1,
            6 => 2,
            7..=11 => 3,
            _ => 4,
        }
    }
}

#[test]
fn writer_matches_direct_masked_suffix_sums() {
    let aux = secret();
    let depth = 5;
    let layout = GkrLayout {
        layers: depth,
        ..GkrLayout::switching()
    };
    let tables: Vec<_> = (0..5)
        .map(|i| kernel::comparison_table(false, i).unwrap())
        .collect();
    let views: Vec<_> = tables
        .iter()
        .map(|(start, rows)| LiveTable {
            start: *start,
            rows,
        })
        .collect();
    let draws = draw_tables(7, [3; 32], vec![1, 2, 3], &views, 16, 4).unwrap();
    let (mut writer, top) = build(layout, &aux, &Short, &draws.groups).unwrap();
    let tables: Vec<_> = (0..13)
        .map(|i| {
            let (y, z) = draws.pairs[group(false, i)];
            reference(i, k(y), k(z), depth)
        })
        .collect();
    let mut base = layout.offset + layout.width + 4;
    let start = base + (1..=depth).map(|d| 4 + 12 * d).sum::<usize>();
    for (i, t) in tables.iter().enumerate() {
        let r = halves(&t[0], &[]);
        let off = start + 28 * i;
        assert_eq!(unmask(&aux, off, top.evals[i]), r);
        let den = r[2] * r[3];
        assert_eq!(k(top.dens[i]) - pad(&aux, off + 20), den);
        assert_eq!(k(top.invs[i]) - pad(&aux, off + 24), den.inv());
        let sum = t[depth]
            .iter()
            .fold(K::zero(), |s, (p, q)| s + *p * q.inv());
        assert_eq!(k(top.sums[i]) - pad(&aux, off + 16), sum);
    }
    let first = [0; 4];
    let zk = [1, 7, 3, 19];
    writer.start(first, zk).unwrap();
    let mut left = vec![k(first)];
    for d in 1..=depth {
        let alpha = [3 * d as u64, 1, 5, 17];
        writer.begin(d, alpha).unwrap();
        let mut prefix = Vec::new();
        for j in 0..d {
            let row = writer.polynomial(j, None).unwrap();
            for x in [K::zero(), K::one(), -K::one(), k([3, 7, 31, 13])] {
                let mut sum = K::zero();
                for bits in 0..(1 << (d - j - 1)) {
                    let mut point = prefix.clone();
                    point.push(x);
                    point.extend((0..d - j - 1).map(|l| scalar((bits >> l) & 1)));
                    let children: Vec<_> = tables.iter().map(|t| halves(&t[d], &point)).collect();
                    sum += eq(&left, &point) * cross(&children, k(alpha))
                        + k(zk) * mask(&aux, base, &point);
                }
                assert_eq!(horner(row, x), sum, "depth {d} round {j}");
            }
            let rho = if j == 1 {
                ONE
            } else {
                [2, (j + d) as u64, 5, 7]
            };
            writer.bind(rho).unwrap();
            prefix.push(k(rho));
        }
        let kids = writer.children().unwrap();
        for (i, t) in tables.iter().enumerate() {
            let pos = start + 48 * 13 + 28 * ((d - 1) * 13 + i);
            assert_eq!(unmask(&aux, pos, kids[i]), halves(&t[d], &prefix));
        }
        let mu = [0, 1, d as u64, 9];
        writer.fold(mu).unwrap();
        left = vec![k(mu)];
        left.extend(prefix);
        base += 4 + 12 * d;
    }
}

#[test]
fn compact_leaves_and_reverse_stacks() {
    let bins: Vec<_> = (0..255).map(|i| [i, 0, 0, 0]).collect();
    let read = |slot, j| kernel::fraction_bin(&Short, false, slot, j).unwrap() as usize;
    for depth in 2..=10 {
        for slot in 0..13 {
            let leaves = kernel::fraction_leaves(&Short, false, slot, depth, &bins).unwrap();
            assert_eq!(leaves.len(), 1 << (depth - 1));
            for (j, &(a, b)) in leaves.iter().enumerate() {
                assert_eq!(a, bins[read(slot, j * 2)]);
                assert_eq!(b, bins[read(slot, j * 2 + 1)]);
            }
            let mut levels = fractions::levels(&leaves, depth);
            assert_eq!(levels.len(), depth - 1);
            for i in 0..depth - 1 {
                assert_eq!(levels.pop().unwrap().len(), 1 << i);
            }
        }
        let mut weights = fractions::weights(&vec![ONE; depth]);
        assert_eq!(weights.len(), depth);
        for i in 0..depth - 1 {
            let row = weights.pop().unwrap();
            assert_eq!(row.len(), 1 << (depth - 2 - i));
            assert_eq!(row.last(), Some(&ONE));
            assert!(row[..row.len() - 1].iter().all(|x| *x == [0; 4]));
        }
        assert_eq!(weights.pop(), Some(vec![]));
    }
    assert_eq!(fractions::weights(&[ONE]), vec![Vec::<Cell>::new()]);
    for (rotation, depth) in [
        (false, 0),
        (true, 1),
        (false, 11),
        (true, 21),
        (true, usize::MAX),
    ] {
        assert!(kernel::fraction_leaves(&Short, rotation, 0, depth, &bins).is_none());
    }
    assert!(kernel::fraction_leaves(&Short, true, 18, 20, &bins).is_none());
    assert!(kernel::fraction_leaves(&Short, false, 13, 10, &bins).is_none());
    assert!(kernel::fraction_leaves(&Short, false, 0, 2, &[]).is_none());
    // The first read succeeds and the adjacent denominator is missing.
    let i = read(12, 0);
    let j = read(12, 1);
    assert!(i < j);
    assert!(kernel::fraction_leaves(&Short, false, 12, 2, &bins[..j]).is_none());
}

#[test]
fn comparison_tables_and_fraction_guards() {
    for (rotation, sizes) in [
        (true, &[257, 256, 1021][..]),
        (false, &[32, 64, 64, 64, 31][..]),
    ] {
        let mut off = 0;
        for (i, &height) in sizes.iter().enumerate() {
            let (start, rows) = kernel::comparison_table(rotation, i).unwrap();
            assert_eq!((start, rows.len()), (off, height));
            off += height;
        }
        assert!(kernel::comparison_table(rotation, sizes.len()).is_none());
    }
    assert!(kernel::fraction_bin(&Short, true, 18, 0).is_none());
    assert!(kernel::fraction_bin(&Short, true, 0, 1048576).is_none());
    assert!(kernel::fraction_bin(&Short, false, 13, 0).is_none());
    assert!(kernel::fraction_bin(&Short, false, 0, 1024).is_none());
    assert!(fractions::header(&secret(), 0, [[0; 4]; 4]).is_none());
    let wrong = fold::LookupGroup::new(1, vec![ONE]).unwrap();
    assert!(fractions::denominators(&[wrong], 1).is_none());
    assert!(fractions::denominators(&[], 1).is_none());
}

fn terminal_columns(layout: GkrLayout, slot: usize, v: &[K], y: K, z: K) -> K {
    if layout.layers == 20 {
        let side = slot / 9;
        let digit = &v[8 * side..8 * side + 8];
        let flag = v[16 + side];
        z + match slot % 9 {
            i @ 0..=3 => digit[i] + y * flag,
            i @ 4..=7 => digit[i],
            _ => scalar(1020) - digit[4] - digit[5] - digit[6] - digit[7] + flag,
        }
    } else {
        z + match slot {
            0 => v[0] + y * v[13],
            12 => v[12] + y * v[24],
            _ => v[slot] + y * v[12 + slot] + y * y * v[13 + slot],
        }
    }
}

fn endpoints(layout: GkrLayout, trace: &StageTrace<'_>, aux: &Auxiliary, proof: NativeBranch) {
    let NativeBranch {
        registered: branch,
        first,
        zk,
        layers,
        ..
    } = proof;
    let rotation = layout.layers == 20;
    let (mut base, rounds, terminal) = layout.regions(layout.slots).unwrap();
    let start = base + 12 * rounds + 4 * layout.layers;
    let mut point = vec![k(first)];
    let mut rows: Vec<_> = branch
        .evals
        .iter()
        .enumerate()
        .map(|(i, r)| unmask(aux, start + 28 * i, *r))
        .collect();
    let mut sums = vec![K::zero(); branch.pairs.len()];
    for (i, &[p0, p1, q0, q1]) in rows.iter().enumerate() {
        let pos = start + 28 * i;
        let sum = k(branch.sums[i]) - pad(aux, pos + 16);
        let den = k(branch.dens[i]) - pad(aux, pos + 20);
        let inv = k(branch.invs[i]) - pad(aux, pos + 24);
        assert_eq!(den, q0 * q1);
        assert_eq!(den * inv, K::one());
        assert_eq!(den * sum, p0 * q1 + p1 * q0);
        sums[group(rotation, i)] += sum;
    }
    // The independently streamed histogram counts both physical copies.
    let mut counts: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
    assert!(kernel::lookup_histogram(trace, rotation, &mut counts));
    let bins = fractions::denominators(branch.batch().groups, layout.width).unwrap();
    for (i, &sum) in sums.iter().enumerate() {
        let (begin, entries) = kernel::comparison_table(rotation, i).unwrap();
        let value = (begin..begin + entries.len())
            .fold(K::zero(), |s, j| s + scalar(counts[j]) * k(bins[j]).inv());
        assert_eq!(value, sum, "table {i}");
    }
    let mut offset = start + 48 * layout.slots;
    assert_eq!(layers.len(), layout.layers);
    for l in &layers {
        let d = point.len();
        assert_eq!(
            (l.polys.len(), l.rho.len(), l.children.len()),
            (d, d, layout.slots)
        );
        let alpha = k(l.alpha);
        let mut claim = K::zero();
        let mut weight = K::one();
        for &[p, q, u, v] in &rows {
            claim += weight * (p + point[0] * (q - p));
            weight *= alpha;
            claim += weight * (u + point[0] * (v - u));
            weight *= alpha;
        }
        let mut total = scalar(1 << d) * pad(aux, base);
        for j in 1..=3 * d {
            total += scalar(1 << (d - 1)) * pad(aux, base + 4 * j);
        }
        claim += k(zk) * total;
        let rho: Vec<_> = l.rho.iter().copied().map(k).collect();
        for (j, &x) in rho.iter().enumerate() {
            let p = l.polys[j];
            assert_eq!(
                claim,
                horner(p, K::zero()) + horner(p, K::one()),
                "d={d} i={j}"
            );
            claim = horner(p, x);
        }
        rows = l
            .children
            .iter()
            .enumerate()
            .map(|(i, r)| unmask(aux, offset + 28 * i, *r))
            .collect();
        assert_eq!(
            claim,
            eq(&point, &rho) * cross(&rows, alpha) + k(zk) * mask(aux, base, &rho)
        );
        point = vec![k(l.mu)];
        point.extend(rho);
        base += 4 + 12 * d;
        offset += 28 * layout.slots;
    }
    assert_eq!((base, offset), (start, terminal.start));
    let frame = branch.terminal_frame;
    let pos = branch.post.len() - 1378 - frame.len();
    assert_eq!(frame, branch.post[pos..pos + frame.len()]);
    let values: Vec<_> = frame[frame.len() - 33 * layout.sources..]
        .chunks_exact(33)
        .enumerate()
        .map(|(i, r)| {
            assert_eq!(r[0], 4);
            k(std::array::from_fn(|j| {
                u64::from_le_bytes(r[1 + 8 * j..9 + 8 * j].try_into().unwrap())
            })) - pad(aux, terminal.start + 4 * i)
        })
        .collect();
    for (i, &[a, b, c, d]) in rows.iter().enumerate() {
        let (y, z) = branch.pairs[group(rotation, i)];
        assert_eq!(a + point[0] * (b - a), K::one());
        assert_eq!(
            c + point[0] * (d - c),
            terminal_columns(layout, i, &values, k(y), k(z)),
            "terminal slot {i}"
        );
    }
}

fn comparison_roots() -> ComparisonRoots {
    ComparisonRoots {
        aux: std::array::from_fn(|i| i as u8),
        rotation: [12; 64],
        switching: [13; 64],
    }
}

// Build the input directly from the registered labels, without the five
// lookup fixtures or the fork helper. Gate and lookup share the 213-byte
// protocol, application and trusted profile prefix.
fn lookup_reference(aux: &Hash, mult: &Hash) -> (Vec<u8>, Vec<Vec<u8>>) {
    use sha3::{
        Shake256,
        digest::{ExtendableOutput, Update, XofReader},
    };
    fn frame(out: &mut Vec<u8>, kind: u8, label: &[u8], msg: &[u8]) {
        out.push(kind);
        out.extend((label.len() as u64).to_le_bytes());
        out.extend(label);
        out.extend((msg.len() as u64).to_le_bytes());
        out.extend(msg);
    }
    let read = |input: &[u8]| {
        let mut hash = Shake256::default();
        hash.update(&[1]);
        hash.update(&7u64.to_le_bytes());
        hash.update(&[3; 32]);
        hash.update(&[1]);
        hash.update(input);
        let mut value = [0; 64];
        hash.finalize_xof().read(&mut value);
        value
    };
    let label = b"classical extension lookup child v1";
    let context = b"packed extension tuple lookup";
    let mut key = vec![];
    let mut root = vec![15];
    root.extend(aux);
    frame(
        &mut key,
        1,
        b"HasteBoots Protocol-14 HVZK aux_mask root v1",
        &root,
    );
    frame(
        &mut key,
        1,
        b"committed-rhs zk gkr mult commitment v1",
        mult,
    );
    frame(&mut key, 1, b"extension lookup multiplicities", &[0]);
    assert_eq!(key.len(), 295);
    frame(&mut key, 6, label, context);
    frame(&mut key, 2, b"classical child seed", &64u64.to_le_bytes());
    let seed = read(&key);
    let mut check = key.clone();
    frame(&mut check, 3, b"classical child seed", &seed);
    frame(&mut check, 8, b"parent checkpoint", &[]);
    let mut child = super::super::FORK.child[..213].to_vec();
    frame(&mut child, 1, b"child label", label);
    frame(&mut child, 1, b"child context", context);
    frame(&mut child, 1, b"parent seed", &seed);
    child.extend(super::super::FORK.identity);
    let tag = b"HasteBoots consumed field bytes v1";
    let messages = vec![key, check, child.clone(), tag.to_vec()];
    let mut receipt = vec![0; 16];
    receipt.extend(read(tag));
    frame(&mut child, 5, b"typed extension identity", &receipt);
    (child, messages)
}

#[test]
fn registered_lookup_forks_match_frames_and_work() {
    use std::cell::RefCell;
    struct Recorder(RefCell<Vec<Vec<u8>>>);
    impl kernel::ForkOracle for Recorder {
        fn read64(&self, input: &[u8]) -> Hash {
            self.start(input);
            kernel::ForkOracle::read64(&Domain::Online(7, [3; 32]).shake(), input)
        }
        fn start(&self, input: &[u8]) {
            self.0.borrow_mut().push(input.to_vec());
        }
    }
    let roots = comparison_roots();
    for mult in [&roots.rotation, &roots.switching] {
        let tape = Recorder(Default::default());
        let (expected, log) = lookup_reference(&roots.aux, mult);
        let child = kernel::lookup_child(&tape, &roots.aux, mult, &LOOKUP);
        assert_eq!(child, expected);
        assert_eq!(child.len(), 1730);
        assert_eq!(tape.0.into_inner(), log);
        assert_eq!(log.iter().map(Vec::len).sum::<usize>(), 2620);
        for domain in [
            Domain::Online(8, [3; 32]),
            Domain::Online(7, [4; 32]),
            Domain::Setup(7, [3; 32]),
        ] {
            assert_ne!(
                kernel::lookup_child(&domain.shake(), &roots.aux, mult, &LOOKUP),
                child
            );
        }
    }
}

// Walk the public frames again, independently reconstructing both input
// streams of each scalar. The recorder itself never performs this replay.
#[derive(Default)]
struct ReferenceRecord {
    prior: Vec<u8>,
    reused: usize,
    compared: usize,
    saved: usize,
    bytes: Vec<u8>,
    starts: usize,
    absorbed: usize,
    blocks: usize,
    trials: usize,
    scalars: usize,
    windows: Vec<(usize, usize)>,
}

impl ReferenceRecord {
    fn checkpoint(&mut self, input: &[u8]) {
        if self.prior.len() <= input.len() {
            self.compared += self.prior.len();
        }
        if input.starts_with(&self.prior) {
            self.reused += self.prior.len();
            self.saved += (42 + self.prior.len()) / 136;
        }
        self.prior.clear();
        self.prior.extend_from_slice(input);
    }

    fn check_cache(&self, record: &ComparisonRecord) {
        assert_eq!(record.reused_bytes(), self.reused);
        assert_eq!(record.saved_blocks(), self.saved);
        assert_eq!(record.compared_bytes(), self.compared);
        assert!(self.reused <= self.compared && self.compared <= self.absorbed);
        assert!(self.saved <= self.blocks);
        eprintln!(
            "SHAKE checkpoint reused {} bytes and {} blocks after comparing {} bytes",
            self.reused, self.saved, self.compared
        );
    }

    // Only run by the ignored full-size integration test. Use real
    // transcript windows and alternate order. Cache timing includes
    // maintaining the replay log. Timing never decides test success.
    fn compare_readers(&self, left: &[u8], right: &[u8], split: usize) {
        use crate::v13::{gate::Streams, kernel::LiveXof};
        use std::{hint::black_box, time::Instant};

        fn read(stream: &impl LiveXof<Streams>, calls: &[(&[u8], usize)]) -> Vec<u8> {
            let mut bytes = Vec::with_capacity(calls.len() * 136);
            for &(message, used) in calls {
                let mut reader = stream.open(message, b"HasteBoots consumed field bytes v1");
                for _ in 0..used / 8 {
                    let word = stream.trial(&mut reader);
                    stream.absorb(&mut reader, &word);
                    bytes.extend(word);
                }
                bytes.extend(stream.digest(reader));
            }
            bytes
        }
        let calls: Vec<_> = self
            .windows
            .iter()
            .enumerate()
            .map(|(i, &(n, used))| {
                let post = if i < split { left } else { right };
                (&post[..n], used)
            })
            .collect();
        let literal = Domain::Online(7, [3; 32]).shake();
        let reference = read(&literal, &calls);
        let mut fresh = Vec::new();
        let mut saved = Vec::new();
        for i in 0..5 {
            for cached in [i % 2 == 0, i % 2 != 0] {
                if cached {
                    let start = Instant::now();
                    let recording = Recording::reserve(7, [3; 32], reference.len()).unwrap();
                    let observed = read(&recording, black_box(&calls));
                    let log = recording.finish();
                    saved.push(start.elapsed());
                    assert_eq!(log.replies(), reference);
                    assert_eq!(log.saved_blocks(), self.saved);
                    assert_eq!(observed, reference);
                } else {
                    let start = Instant::now();
                    let observed = read(&literal, black_box(&calls));
                    fresh.push(start.elapsed());
                    assert_eq!(observed, reference);
                }
            }
        }
        fresh.sort();
        saved.sort();
        eprintln!(
            "{} scalar streams, median of five, fresh {:?}, cached with logging {:?}",
            calls.len(),
            fresh[2],
            saved[2]
        );
    }

    fn request(&mut self, message: &[u8], len: usize) -> Vec<u8> {
        use sha3::digest::{ExtendableOutput, Update, XofReader};
        let mut shake = Domain::Online(7, [3; 32]).shake();
        shake.update(message);
        self.starts += 1;
        self.absorbed += message.len();
        self.blocks += (message.len() + 43).div_ceil(136);
        let mut out = vec![0; len];
        shake.finalize_xof().read(&mut out);
        self.bytes.extend(&out);
        out
    }

    fn branch(&mut self, branch: &RegisteredBranch, aux: &Hash, mult: &Hash) {
        let (pre, inputs) = lookup_reference(aux, mult);
        for (input, width) in inputs.iter().zip([64, 64, 0, 64]) {
            self.request(input, width);
        }
        assert!(branch.post.starts_with(&pre));
        let start = self.trials;
        self.scalars_in(&branch.post, pre.len());
        assert_eq!(self.trials - start, branch.trials);
    }

    fn scalars_in(&mut self, post: &[u8], mut pos: usize) {
        let mut receipt = None;
        let word = |i| u64::from_le_bytes(post[i..i + 8].try_into().unwrap()) as usize;
        while pos < post.len() {
            let kind = post[pos];
            let n = word(pos + 1);
            let label = &post[pos + 9..pos + 9 + n];
            let size = word(pos + 9 + n);
            pos += 17 + n;
            let msg = &post[pos..pos + size];
            pos += size;
            match kind {
                1 => assert!(receipt.is_none()),
                4 => {
                    assert_eq!(size, 24);
                    assert_eq!(word(pos - 8), 4);
                    assert!(receipt.replace((pos, label)).is_none());
                }
                5 => {
                    let (pending, name) = receipt.take().unwrap();
                    assert_eq!(name, label);
                    assert_eq!(size, 80);
                    let used = u128::from_le_bytes(msg[..16].try_into().unwrap());
                    assert!((32..=72).contains(&used) && used % 8 == 0);
                    self.windows.push((pending, used as usize));
                    self.checkpoint(&post[..pending]);
                    let words = self.request(&post[..pending], used as usize);
                    let mut accepted = 0;
                    for trial in words.chunks_exact(8) {
                        assert!(accepted < 4);
                        accepted += usize::from(
                            u64::from_le_bytes(trial.try_into().unwrap()) < 0xffff_ffff_0000_0001,
                        );
                        self.trials += 1;
                    }
                    assert_eq!(accepted, 4);
                    let mut key = b"HasteBoots consumed field bytes v1".to_vec();
                    key.extend(words);
                    assert_eq!(self.request(&key, 64), msg[16..]);
                    self.scalars += 1;
                }
                _ => panic!("unexpected frame kind {kind}"),
            }
        }
        assert!(receipt.is_none());
    }
}

fn check_stages(branches: &Comparisons, veil: &crate::v13::veil::VeilJob) {
    use crate::v13::replay::{self, Collector, ReplayStep, VeilPlan};

    let stages = branches.stages(7, [3; 32], veil).unwrap();
    let mut expected = ReferenceRecord::default();
    let mut replies = stages.record.replies();
    let mut commands = 0;
    for (branch, output, rotation, count, head_bytes, growth) in [
        (
            &branches.rotation,
            &stages.rotation,
            true,
            190,
            14108,
            6005 + 50 + 13081 + 1356 * 186,
        ),
        (
            &branches.switching,
            &stages.switching,
            false,
            29,
            18401,
            851 + 50 + 13081 + 1356 * 25,
        ),
    ] {
        assert_eq!(branch.head.len(), head_bytes);
        assert!(branch.registered.post.starts_with(&branch.head));
        assert!(output.0.starts_with(&branch.head));
        assert_eq!(output.0.len(), head_bytes + growth);
        assert_eq!(output.1.len(), count);
        let StagePlan::Gamma(row, cross, middle, suffix, folds) = &branch.stage else {
            panic!("expected a fresh stage")
        };
        assert!(output.0[head_bytes..].starts_with(row));
        assert!(middle.is_empty() && suffix.is_empty());
        let base = StagePlan::Gamma(row.clone(), cross.clone(), vec![], vec![], *folds);
        let plan = VeilPlan::new(base, veil.bank(rotation)).unwrap();
        let mut replay = replay::scalar_chain(branch.head.clone(), 9, plan);
        loop {
            match replay.step() {
                ReplayStep::Need(next, n) => {
                    commands += 1;
                    let (answer, rest) = replies.split_at(n);
                    replies = rest;
                    replay = next.resume(answer.to_vec());
                }
                ReplayStep::Done(Some(out)) => {
                    assert_eq!(output, &out);
                    break;
                }
                _ => panic!("stage replay failed"),
            }
        }
        expected.scalars_in(&output.0, head_bytes);
    }
    assert!(replies.is_empty());
    assert_eq!(expected.scalars, 219);
    assert_eq!(commands, expected.trials + 657);
    assert_eq!(stages.record.commands(), commands);
    assert_eq!(stages.record.replies(), expected.bytes);
    assert_eq!(stages.record.starts(), 438);
    assert_eq!(stages.record.starts(), expected.starts);
    assert_eq!(stages.record.absorbed(), expected.absorbed);
    assert_eq!(expected.absorbed, 29594929 + 8 * expected.trials);
    assert!(expected.blocks <= 218298);
    assert_eq!(stages.record.rate_blocks(), expected.blocks);
    expected.check_cache(&stages.record);
    expected.compare_readers(&stages.rotation.0, &stages.switching.0, 190);
    assert!(expected.saved * 100 > expected.blocks * 97);
    assert_eq!(expected.bytes.len(), 14016 + 8 * expected.trials);
    assert!(expected.bytes.len() <= 29784);
    eprintln!(
        "stages in {} trials, {} bytes, {} input bytes, {} blocks",
        expected.trials,
        expected.bytes.len(),
        expected.absorbed,
        expected.blocks
    );
}

fn check_record(branches: &Comparisons, roots: &ComparisonRoots) {
    let mut expected = ReferenceRecord::default();
    expected.branch(&branches.rotation.registered, &roots.aux, &roots.rotation);
    assert_eq!(expected.scalars, 259);
    expected.branch(&branches.switching.registered, &roots.aux, &roots.switching);
    assert_eq!(expected.scalars, 347);
    let record = &branches.record;
    assert_eq!(record.replies(), expected.bytes);
    assert_eq!(record.commands(), 1055 + expected.trials);
    assert_eq!(record.starts(), 702);
    assert_eq!(record.starts(), expected.starts);
    assert_eq!(record.absorbed(), expected.absorbed);
    assert_eq!(record.rate_blocks(), expected.blocks);
    expected.check_cache(record);
    expected.compare_readers(
        &branches.rotation.registered.post,
        &branches.switching.registered.post,
        259,
    );
    assert!(expected.saved * 100 > expected.blocks * 97);
    assert_eq!(record.replies().len(), 22592 + 8 * expected.trials);
    assert!(record.replies().len() <= 47576);
    eprintln!(
        "{} trials, {} commands, {} answer bytes, {} input bytes, {} rate blocks",
        expected.trials,
        record.commands(),
        expected.bytes.len(),
        record.absorbed(),
        record.rate_blocks()
    );
}

#[test]
#[ignore = "full native comparison trees and terminal banks"]
fn native_writer_both_branches() {
    use crate::v13::{native, rows::PublicKey};
    let empty = || [vec![F::new(0); 1024], vec![F::new(0); 1024]];
    let mut blind = vec![empty(); 728 * 16];
    for (i, row) in blind.iter_mut().enumerate() {
        row[0][i % 1024] = F::new((i as u64 + 1) * 983);
        row[1][(i + 37) % 1024] = F::new((i as u64 + 1) * 673);
    }
    let key = PublicKey::new(blind, vec![empty(); 13]).unwrap();
    let pair = native::Pair::new(std::array::from_fn(|i| {
        (i as u64 + 1).wrapping_mul(0x61c8_8646_80b5_83eb)
    }))
    .unwrap();
    let trace = key.stage_trace(&pair);
    let aux = secret();
    for layout in [GkrLayout::switching(), GkrLayout::rotation()] {
        assert!(
            layout
                .prove(7, [3; 32], vec![], &trace, &aux, 3, 4)
                .is_none()
        );
        assert!(
            layout
                .prove(7, [3; 32], vec![], &trace, &aux, 16, 0)
                .is_none()
        );
    }
    let roots = comparison_roots();
    let start = std::time::Instant::now();
    let branches = Comparisons::prove(7, [3; 32], &roots, &trace, &aux).unwrap();
    eprintln!("registered pair in {:?}", start.elapsed());
    check_record(&branches, &roots);
    use rand::{SeedableRng, rngs::StdRng};
    let mut veil = crate::v13::veil::VeilJob::sample(&mut StdRng::seed_from_u64(902)).unwrap();
    veil.auxiliary.copy_from_slice(&*aux);
    check_stages(&branches, &veil);
    let mut br = [[0; 4]; 1534];
    let mut ks = [[0; 4]; 255];
    branches.columns(&mut br, &mut ks).unwrap();
    for (layout, proof, mult, column) in [
        (
            GkrLayout::rotation(),
            branches.rotation,
            &roots.rotation,
            br.as_slice(),
        ),
        (
            GkrLayout::switching(),
            branches.switching,
            &roots.switching,
            ks.as_slice(),
        ),
    ] {
        let (pre, _) = lookup_reference(&roots.aux, mult);
        assert!(proof.registered.post.starts_with(&pre));
        let mut w = k(proof.registered.delta);
        let mut i = 0;
        for (g, &(y, z)) in proof.registered.pairs.iter().enumerate() {
            let (start, rows) = kernel::comparison_table(layout.layers == 20, g).unwrap();
            assert_eq!(i, start);
            for row in rows {
                let mut den = k(z);
                let mut pow = K::one();
                for word in row {
                    den += pow * scalar(word);
                    pow *= k(y);
                }
                assert_eq!(k(column[i]), w * den.inv());
                i += 1;
            }
            w *= k(proof.registered.delta);
        }
        assert_eq!(i, column.len());
        endpoints(layout, &trace, &aux, proof);
    }
}

#[test]
fn writer_guards_and_one_time_tree_moves() {
    let mut tree = Tree::new(vec![(ONE, ONE); 4], 3);
    assert!(tree.root().is_some());
    assert!(!tree.load(0, false));
    assert!(!tree.load(3, false));
    assert!(tree.load(1, false));
    assert!(tree.root().is_none());
    assert!(!tree.load(1, false));
    assert!(tree.load(2, false));
    assert!(!tree.load(2, false));
    assert!(tree.load(3, true));

    let aux = secret();
    let trees = vec![Tree::new(vec![(ONE, ONE); 2], 2)];
    let mut writer = Writer::new(&aux, trees, 2, 1, 0, 44);
    assert!(writer.begin(1, ONE).is_none());
    assert!(writer.polynomial(0, None).is_none());
    assert!(writer.bind(ONE).is_none());
    assert!(writer.children().is_none());
    assert!(writer.fold(ONE).is_none());
    writer.start(ONE, ONE).unwrap();
    assert!(writer.begin(2, ONE).is_none());
    for d in 1..=2 {
        writer.begin(d, ONE).unwrap();
        assert!(writer.begin(d, ONE).is_none());
        for i in 0..d {
            assert!(writer.children().is_none());
            assert!(writer.bind(ONE).is_none());
            assert!(writer.polynomial(i + 1, None).is_none());
            writer.polynomial(i, None).unwrap();
            assert!(writer.polynomial(i, None).is_none());
            writer.bind(ONE).unwrap();
        }
        assert!(writer.bind(ONE).is_none());
        assert!(writer.polynomial(d, None).is_none());
        assert_eq!(writer.children().unwrap().len(), 1);
        writer.fold(ONE).unwrap();
    }
    assert!(writer.begin(3, ONE).is_none());
}

#[test]
fn indexed_workers_preserve_transcript_order() {
    let aux = secret();
    let layout = GkrLayout::switching();
    let tables: Vec<_> = (0..5)
        .map(|i| kernel::comparison_table(false, i).unwrap())
        .collect();
    let views: Vec<_> = tables
        .iter()
        .map(|(start, rows)| LiveTable {
            start: *start,
            rows,
        })
        .collect();
    let draws = draw_tables(7, [3; 32], vec![1, 2, 3], &views, 16, 4).unwrap();
    let run = |threads| {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        pool.install(|| {
            let (mut writer, top) = build(layout, &aux, &Short, &draws.groups).unwrap();
            let mut frames = top.evals;
            writer.start(ONE, [3, 4, 7, 11]).unwrap();
            for d in 1..=layout.layers {
                writer.begin(d, [13, 17, d as u64, 23]).unwrap();
                for i in 0..d {
                    frames.push(writer.polynomial(i, None).unwrap());
                    writer.bind([i as u64, d as u64, 3, 4]).unwrap();
                }
                frames.extend(writer.children().unwrap());
                writer.fold([17, 5, d as u64, 7]).unwrap();
            }
            (frames, top.sums, top.dens, top.invs)
        })
    };
    let serial = run(1);
    assert_eq!(serial.0.len(), layout.slots * 11 + 55);
    assert_eq!(serial, run(4));
}

#[test]
fn stage_rejections_and_exhaustion_match_replay() {
    use crate::v13::replay::{self, Collector, ReplayStep, VeilPlan};
    use rand::{SeedableRng, rngs::StdRng};
    use std::cell::RefCell;

    struct Script {
        fail: usize,
        log: RefCell<kernel::ReplyTape>,
    }

    impl kernel::LiveXof<(usize, usize)> for Script {
        fn open(&self, pending: &[u8], tag: &[u8; 34]) -> (usize, usize) {
            assert_eq!(tag, b"HasteBoots consumed field bytes v1");
            let mut log = self.log.borrow_mut();
            let index = log.starts / 2;
            assert_eq!(log.starts, 2 * index);
            log.request(pending.len());
            (index, 0)
        }

        fn trial(&self, state: &mut (usize, usize)) -> [u8; 8] {
            assert!(state.1 < 9);
            // Five rejections and four canonical words. One extra rejection
            // in the selected draw exhausts exactly the registered budget.
            let word = if state.1 < 5 || (state.0 == self.fail && state.1 == 8) {
                0xffff_ffff_0000_0001
            } else {
                (10 * state.0 + state.1) as u64
            };
            state.1 += 1;
            let bytes = word.to_le_bytes();
            self.log.borrow_mut().read(&bytes);
            bytes
        }

        fn absorb(&self, _: &mut (usize, usize), word: &[u8; 8]) {
            assert!(self.log.borrow().bytes.ends_with(word));
        }

        fn digest(&self, (i, used): (usize, usize)) -> Hash {
            assert_eq!(used, 9);
            assert!(i < self.fail);
            let mut log = self.log.borrow_mut();
            let digest = [i as u8; 64];
            log.request(34 + 8 * used);
            log.read(&digest);
            digest
        }
    }

    let coins = crate::v13::veil::VeilJob::sample(&mut StdRng::seed_from_u64(89)).unwrap();
    for fail in 0..=29 {
        let script = Script {
            fail,
            log: RefCell::new(kernel::ReplyTape::new(Vec::new())),
        };
        let pre = vec![39; 18401];
        let fresh = || kernel::switching_stage(&[0; 100]);
        let live = kernel::live_veil(
            &script,
            pre.clone(),
            include_bytes!("../../scalar.bin"),
            &fresh(),
            coins.bank(false),
        );
        let tape = script.log.into_inner();
        let success = fail == 29;
        assert_eq!(live.is_some(), success);
        assert_eq!(tape.commands, 12 * fail + if success { 0 } else { 10 });
        assert_eq!(tape.bytes.len(), 136 * fail + if success { 0 } else { 72 });
        assert_eq!(tape.starts, 2 * fail + usize::from(!success));
        if let Some((post, words)) = &live {
            assert_eq!(tape.absorbed, 1162126 + 8 * 9 * 29);
            assert_eq!(post.len(), 66283);
            assert_eq!(words.len(), 29);
            for (i, row) in words.iter().enumerate() {
                let x = (10 * i + 5) as u64;
                assert_eq!(row, &[x, x + 1, x + 2, x + 3]);
            }
        }
        let plan = VeilPlan::new(fresh(), coins.bank(false)).unwrap();
        let mut state = replay::scalar_chain(pre, 9, plan);
        let mut remaining = tape.bytes.as_slice();
        let mut debit = 0;
        loop {
            match state.step() {
                ReplayStep::Need(next, n) => {
                    debit += 1;
                    let (answer, rest) = remaining.split_at(n);
                    remaining = rest;
                    state = next.resume(answer.to_vec());
                }
                ReplayStep::Done(value) => {
                    assert_eq!(value, live);
                    break;
                }
                ReplayStep::Reject => panic!("a complete reply tape was rejected"),
            }
        }
        assert!(remaining.is_empty());
        assert_eq!(debit, tape.commands);
    }
}

#[test]
fn prefix_state_survives_resets_and_independent_readers() {
    use kernel::LiveXof;
    let tag = b"HasteBoots consumed field bytes v1";
    let online = Domain::Online(7, [3; 32]).shake();
    let other = Domain::Online(7, [4; 32]).shake();
    let cached = Recording::reserve(7, [3; 32], 8192).unwrap();
    let mut billing = ReferenceRecord::default();
    let mut sequence = vec![vec![]];
    for n in [1, 93, 94, 95, 95, 229, 230, 231, 4096, 4097, 4] {
        sequence.push(vec![9; n]);
    }
    for i in [0, 1, 1024, 4096] {
        let unchanged = vec![9; 4097];
        let mut different = unchanged.clone();
        different[i] ^= 1;
        sequence.extend([unchanged, different]);
    }
    sequence.extend([vec![], vec![], vec![9; 4096]]);
    let mut live = Vec::new();
    for msg in &sequence {
        billing.checkpoint(msg);
        let a = cached.open(msg, tag);
        let b = online.open(msg, tag);
        let c = other.open(msg, tag);
        live.push((msg, a, b, c));
    }
    // Every outstanding reader must still squeeze its own original input.
    for (msg, mut a, mut b, mut c) in live {
        let mut key = tag.to_vec();
        let reference = billing.request(msg, 18 * 8);
        for chunk in reference.chunks_exact(8) {
            let word = cached.trial(&mut a);
            assert_eq!(word, online.trial(&mut b));
            assert_eq!(word, chunk);
            assert_ne!(word, other.trial(&mut c));
            cached.absorb(&mut a, &word);
            online.absorb(&mut b, &word);
            key.extend(word);
        }
        let receipt = cached.digest(a);
        assert_eq!(receipt, online.digest(b));
        assert_eq!(receipt.as_slice(), billing.request(&key, 64));
    }
    let tape = cached.finish();
    billing.check_cache(&tape);
    assert_eq!(tape.absorbed(), billing.absorbed);
    assert_eq!(tape.rate_blocks(), billing.blocks);
    assert_eq!(tape.replies(), billing.bytes);
    assert_eq!(tape.starts(), billing.starts);
    assert_eq!(tape.commands(), 21 * sequence.len());
}
