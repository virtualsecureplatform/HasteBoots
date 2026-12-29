//! Read the deferred statement before the fork and its physical rows
//! before gamma. Repeat the high-variable folds directly on the words
//! in the messages. Only public identifiers, sizes and comparisons
//! with earlier messages survive gamma.
#[path = "projection.rs"]
pub(super) mod projection;
#[path = "terminals.rs"]
pub(super) mod terminals;
use super::{Bytes, Digest512, Instance};

const PRIME: u64 = 0xffff_ffff_0000_0001;
const LOGICAL_ROWS: usize = 8;

impl Bytes<'_> {
    fn canonical(&mut self, count: usize) -> Option<Vec<u64>> {
        (self.count()? == count).then_some(())?;
        (0..count)
            .map(|_| {
                let x = u64::from_le_bytes(self.take()?);
                (x < PRIME).then_some(x)
            })
            .collect()
    }

    fn matrix(&mut self, w: usize) -> Option<Vec<u64>> {
        (self.count()? == w).then_some(())?;
        self.canonical(w * w)
    }

    fn mapping(&mut self) -> Option<Layout> {
        let n = self.count()?;
        (n > 0 && n <= LOGICAL_ROWS && self.count()? == LOGICAL_ROWS).then_some(())?;
        let mut seen = vec![false; n];
        let mut rows = [None; LOGICAL_ROWS];
        for entry in &mut rows {
            match self.take::<1>()?[0] {
                0 => {}
                1 => {
                    let j = self.count()?;
                    *seen.get_mut(j)? = true;
                    *entry = Some(j);
                }
                _ => return None,
            }
        }
        seen.iter().all(|&x| x).then_some(Layout { n, rows })
    }
}

struct Layout {
    n: usize,
    rows: [Option<usize>; LOGICAL_ROWS],
}

// Matrices are row-major. The first fold binds the least significant bit.
type Pair = [Vec<u64>; 2];

fn top(w: usize, layout: &Layout, phys: &[u64], pairs: &[Pair]) -> Vec<u64> {
    let mut values = vec![0; LOGICAL_ROWS * w];
    for (k, &j) in layout.rows.iter().enumerate() {
        if let Some(j) = j {
            values[k * w..(k + 1) * w].copy_from_slice(&phys[j * w..(j + 1) * w]);
        }
    }
    for pair in pairs {
        let mut next = vec![0; values.len() / 2];
        for (prev, out) in values.chunks_exact(2 * w).zip(next.chunks_exact_mut(w)) {
            for (block, matrix) in prev.chunks_exact(w).zip(pair) {
                for (row, target) in matrix.chunks_exact(w).zip(out.iter_mut()) {
                    for (&x, &y) in row.iter().zip(block) {
                        let z = u128::from(*target) + u128::from(x) * u128::from(y);
                        *target = (z % u128::from(PRIME)) as u64;
                    }
                }
            }
        }
        values = next;
    }
    values
}

#[derive(Default)]
struct Stage {
    tables: Vec<usize>,
    ntt: bool,
    high: Vec<Vec<Pair>>,
    claims: Vec<Vec<Vec<u64>>>,
}

pub(super) struct Declaration {
    lift: bool,
    width: usize,
    context: Digest512,
    roots: Vec<Digest512>,
    stages: Vec<Stage>,
    layouts: Option<Vec<Layout>>,
    transforms: bool,
    folded: bool,
    shared_queries: bool,
    lookup_query: Vec<u8>,
}

impl Declaration {
    pub(super) fn read(b: &mut Bytes<'_>, lift: bool, degree: usize) -> Option<Self> {
        let width: usize = match degree {
            6 => 8,
            4 => 4,
            _ => return None,
        };
        let vars = (if lift { 21 } else { 11 }) - width.ilog2() as usize;
        let context = Digest512(b.take()?);
        let roots = b.digests()?;
        let n = b.count()?;
        (n > 0 && !roots.is_empty()).then_some(())?;
        let mut stages = Vec::new();
        for _ in 0..n {
            let count = b.count()?;
            (1..=roots.len()).contains(&count).then_some(())?;
            let mut stage = Stage::default();
            let mut used = vec![false; roots.len()];
            for _ in 0..count {
                let t = b.count()?;
                let old = used.get_mut(t)?;
                (!*old).then_some(())?;
                *old = true;
                stage.tables.push(t);
            }
            stages.push(stage);
        }
        (b.count()? == n).then_some(())?;
        // The shared product and public key use exactly the same query
        // list. Compare the full encoding before discarding low variables.
        let product = if lift { 0 } else { n.saturating_sub(3) / 2 };
        let mut first = None;
        let mut shared_queries = false;
        let mut lookup_query = Vec::new();
        for (i, stage) in stages.iter_mut().enumerate() {
            let start = b.0;
            let count = b.count()?;
            (count > 0).then_some(())?;
            for _ in 0..count {
                (b.count()? == vars).then_some(())?;
                let mut high = Vec::new();
                for k in 0..vars {
                    let pair = [b.matrix(width)?, b.matrix(width)?];
                    if lift && k >= vars - 3 {
                        high.push(pair);
                    }
                }
                stage.high.push(high);
            }
            let raw = &start[..start.len() - b.0.len()];
            if i == product {
                first = Some(raw);
            } else if i == product + 1 {
                shared_queries = first == Some(raw);
            } else if i == product + 2 {
                lookup_query.extend_from_slice(raw);
            }
        }
        (b.count()? == n).then_some(())?;
        for stage in &mut stages {
            (b.count()? == stage.tables.len()).then_some(())?;
            for _ in &stage.tables {
                (b.count()? == stage.high.len()).then_some(())?;
                let claims = (0..stage.high.len())
                    .map(|_| b.canonical(width))
                    .collect::<Option<_>>()?;
                stage.claims.push(claims);
            }
        }
        Some(Self {
            lift,
            width,
            context,
            roots,
            stages,
            layouts: None,
            transforms: false,
            folded: false,
            shared_queries,
            lookup_query,
        })
    }

    pub(super) fn layout(&mut self, b: &mut Bytes<'_>) -> Option<()> {
        (self.lift && self.layouts.is_none() && b.count()? == self.roots.len()).then_some(())?;
        self.layouts = Some(
            (0..self.roots.len())
                .map(|_| b.mapping())
                .collect::<Option<_>>()?,
        );
        Some(())
    }

    pub(super) fn ntt(&mut self, b: &mut Bytes<'_>) -> Option<()> {
        (self.layouts.is_some() == self.lift
            && !self.transforms
            && !self.folded
            && b.count()? == self.stages.len())
        .then_some(())?;
        for stage in &mut self.stages {
            stage.ntt = match b.take::<1>()?[0] {
                0 => false,
                1 if b.count()? == 1024 => true,
                _ => return None,
            };
        }
        self.transforms = self.stages.iter().any(|s| s.ntt);
        self.transforms.then_some(())
    }

    pub(super) fn rows(&mut self, b: &mut Bytes<'_>) -> Option<()> {
        let layouts = self.layouts.as_ref()?;
        (self.transforms && !self.folded && b.count()? == self.stages.len()).then_some(())?;
        for s in &self.stages {
            (b.count()? == s.tables.len()).then_some(())?;
            for (&t, claims) in s.tables.iter().zip(&s.claims) {
                let layout = &layouts[t];
                (b.count()? == s.high.len()).then_some(())?;
                for (q, value) in s.high.iter().zip(claims) {
                    let flat = b.canonical(self.width * layout.n)?;
                    (top(self.width, layout, &flat, q) == *value).then_some(())?;
                }
            }
        }
        self.folded = true;
        Some(())
    }

    pub(super) fn finish(self) -> Option<Summary> {
        (self.transforms && self.folded == self.lift).then_some(())?;
        let layouts_ok = self.layouts.as_ref().is_none_or(|v| {
            v.iter().all(|t| {
                (t.n == 3 || t.n == 6)
                    && t.rows.iter().enumerate().all(|(i, &j)| {
                        let expected = if i % 4 == 3 {
                            None
                        } else {
                            Some((if t.n == 3 { 0 } else { 3 * (i / 4) }) + i % 4)
                        };
                        j == expected
                    })
            })
        });
        let rows: Vec<_> = match self.layouts {
            None => vec![1; self.roots.len()],
            Some(v) => v.into_iter().map(|l| l.n).collect(),
        };
        let terms = self
            .stages
            .iter()
            .flat_map(|s| s.tables.iter())
            .map(|&t| rows[t])
            .sum();
        Some(Summary {
            lift: self.lift,
            width: self.width,
            context: self.context,
            roots: self.roots,
            layouts_ok,
            rows,
            requests: self
                .stages
                .into_iter()
                .map(|s| Request {
                    tables: s.tables,
                    queries: s.high.len(),
                    ntt: s.ntt,
                })
                .collect(),
            terms,
        })
    }
}

// The order fixes the outer powers of rho. Keep the counts and the
// transform flag for each stage, even when two stages use the same table.
#[derive(Debug, PartialEq, Eq)]
struct Request {
    tables: Vec<usize>,
    queries: usize,
    ntt: bool,
}

fn native_requests(
    lift: bool,
    prefix: bool,
    gates: usize,
    width: usize,
    roots: &[Digest512],
) -> Option<Vec<Request>> {
    if !(1..=1024).contains(&gates) {
        return None;
    }
    let direct = !prefix && gates == 1;
    let (stride, digits, flags) = if lift {
        (if prefix { 19 } else { 20 }, 16, 2)
    } else {
        (26, 13, 12)
    };
    let tail = stride * gates;
    (roots.len() == tail + digits).then_some(())?;
    let keys = if direct { stride - flags } else { tail };
    let borrows = if direct {
        keys + digits
    } else {
        stride - flags
    };
    let shared = match (gates, width) {
        (1, 4 | 8) => 1,
        (_, 4) => 3,
        (_, 8) => 6,
        _ => return None,
    };
    let grouped = |first, count| {
        (0..gates)
            .flat_map(|g| g * stride + first..g * stride + first + count)
            .collect::<Vec<_>>()
    };
    let mut sources: Vec<_> = (0..gates)
        .flat_map(|g| {
            let base = g * stride;
            (base..base + digits).chain(base + borrows..base + borrows + flags)
        })
        .collect();
    if direct {
        // Only this path opens the first representative of each equal
        // commitment. The batched paths expand every virtual slot.
        let mut seen = std::collections::HashSet::new();
        sources.retain(|&i| seen.insert(roots[i]));
    }
    let mut out = Vec::new();
    let mut add = |tables, queries, ntt| {
        out.push(Request {
            tables,
            queries,
            ntt,
        })
    };
    if !lift {
        for g in 0..gates {
            let base = g * stride;
            add((base..base + digits).collect(), 1, false);
        }
    }
    add(grouped(0, digits + 1), shared, true);
    add((keys..keys + digits).collect(), shared, false);
    add(sources, 1, false);
    if !lift {
        for g in 0..gates {
            add(vec![g * stride + digits], 1, false);
        }
    } else if prefix {
        // One strict comparison per round bit, then the two digit
        // halves and the untransformed final sum.
        add(grouped(16, 1), 10, true);
        add(grouped(0, 8), 1, true);
        add(grouped(8, 8), 1, true);
        add(grouped(16, 1), 1, false);
    } else {
        for g in 0..gates {
            let base = g * stride;
            // The state uses the base query, two endpoints, ten
            // successor queries and the wrap query.
            add(vec![base + 17], 14, false);
            add(vec![base + 16], 2, false);
            add(vec![base + 17], 1, true);
            add((base..base + 8).collect(), 1, true);
            add((base + 8..base + 16).collect(), 1, true);
        }
    }
    Some(out)
}

pub(super) struct Summary {
    pub(super) lift: bool,
    width: usize,
    pub(super) context: Digest512,
    roots: Vec<Digest512>,
    layouts_ok: bool,
    rows: Vec<usize>,
    requests: Vec<Request>,
    terms: usize,
}

impl Summary {
    pub(super) fn ordered(&self, prefix: bool, gates: usize) -> bool {
        if !self.lift {
            return self.rows.len() == 26 * gates + 13;
        }
        let stride = if prefix { 19 } else { 20 };
        self.layouts_ok
            && self.rows.len() == stride * gates + 16
            && self.rows.iter().enumerate().all(|(i, &n)| {
                let dup = if !prefix && gates == 1 {
                    i < 16 || i >= 34
                } else {
                    i < stride * gates && (i % stride < 16 || i % stride >= stride - 2)
                };
                n == if dup { 3 } else { 6 }
            })
    }

    pub(super) fn scheduled(&self, prefix: bool, gates: usize) -> bool {
        native_requests(self.lift, prefix, gates, self.width, &self.roots)
            .is_some_and(|expected| expected == self.requests)
    }

    pub(super) fn matches(&self, opened: &Instance, gates: usize, degree: usize) -> bool {
        self.lift == opened.lift
            && self.width == degree.next_power_of_two()
            && self.terms <= 320 * gates + 96
            && self
                .roots
                .iter()
                .copied()
                .eq(opened.tables.iter().map(|t| t.bound))
            && self
                .rows
                .iter()
                .copied()
                .eq(opened.tables.iter().map(|t| t.rows))
    }
}

#[cfg(test)]
mod tests {
    use super::super::Messages;
    use super::*;

    fn wire(value: impl serde::Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(value, bincode::config::standard()).unwrap()
    }

    fn vector(w: usize, a: u64, b: u64) -> Vec<[u8; 8]> {
        let mut v = vec![[0; 8]; w];
        v[0] = a.to_le_bytes();
        v[1] = b.to_le_bytes();
        v
    }

    // Select logical row 3 via low bits 1, 1, 0. The first matrix
    // exchanges and scales the lanes, the others scale by 5 and 7.
    fn statement(w: usize, tables: Vec<usize>, expected: u64) -> Vec<u8> {
        statement_for(21, w, tables, expected)
    }

    fn statement_for(bits: usize, w: usize, tables: Vec<usize>, expected: u64) -> Vec<u8> {
        let vars = bits - w.ilog2() as usize;
        let z = (w, vec![[0u8; 8]; w * w]);
        let mut q = vec![[z.clone(), z]; vars];
        q[vars - 3][1].1[1] = 2u64.to_le_bytes();
        q[vars - 3][1].1[w] = 3u64.to_le_bytes();
        for i in 0..2 {
            q[vars - 2][1].1[i * (w + 1)] = 5u64.to_le_bytes();
            q[vars - 1][0].1[i * (w + 1)] = 7u64.to_le_bytes();
        }
        let d = Digest512::default();
        wire((
            d,
            vec![d, d],
            vec![tables],
            vec![vec![q]],
            vec![vec![vec![vector(w, expected, PRIME - 315)]]],
        ))
    }

    fn maps(second: usize) -> Vec<u8> {
        wire(vec![
            (
                2usize,
                vec![
                    Some(0usize),
                    None,
                    Some(0),
                    Some(second),
                    None,
                    None,
                    None,
                    None
                ]
            );
            2
        ])
    }

    fn answers(w: usize) -> Vec<u8> {
        let mut vals = vector(w, 1, 0);
        vals.extend(vector(w, PRIME - 3, 7));
        wire(vec![vec![vec![vals]]])
    }

    fn batch(width: usize, st: &[u8], map: &[u8], ntt: &[u8], ans: &[u8]) -> Option<Messages> {
        let mut m = Messages::default();
        let d = Some(if width == 8 { 6 } else { 4 });
        m.append(
            false,
            d,
            b"HasteBoots deferred multi-stage WHIR claims v1",
            st,
        )?;
        m.draw(b"classical child seed")?;
        m.draw(b"typed extension identity")?;
        m.append(true, d, b"LiftWHIR deferred row layouts v1", map)?;
        m.append(true, d, b"WHIR deferred stage virtual NTT v1", ntt)?;
        m.append(true, d, b"LiftWHIR deferred row evals v1", ans)?;
        m.draw(b"WHIR deferred batch gamma v1")?;
        Some(m)
    }

    fn distinct(count: usize) -> Vec<Digest512> {
        (0..count)
            .map(|i| {
                let mut d = Digest512::default();
                d.0[..8].copy_from_slice(&(i as u64).to_le_bytes());
                d
            })
            .collect()
    }

    #[test]
    #[ignore = "requires HAYATE_AUDIT_FIXTURES from HayatePlan.lean --suite"]
    fn pq128_openings_match_lean() {
        let path = std::env::var_os("HAYATE_AUDIT_FIXTURES").expect("set HAYATE_AUDIT_FIXTURES");
        let all = std::fs::read_to_string(path).expect("read Lean plans");
        let (_, plans) = all.split_once("--openings--\n").expect("missing openings");
        let mut lines = plans.lines();
        for k in [1, 2, 3, 1024] {
            for layout in [16, 17] {
                for lift in [true, false] {
                    for period in [0, 1, 7] {
                        let name = format!("opening {layout} {k} {lift} {period}");
                        assert_eq!(lines.next(), Some(name.as_str()));
                        let (stride, keys) = match (lift, layout) {
                            (true, 16) => (20, 16),
                            (true, _) => (19, 16),
                            (false, _) => (26, 13),
                        };
                        let mut roots = distinct(stride * k + keys);
                        if period > 0 {
                            for i in period..roots.len() {
                                roots[i] = roots[i % period];
                            }
                        }
                        let stages = native_requests(lift, layout == 17, k, 8, &roots).unwrap();
                        for (i, stage) in stages.iter().enumerate() {
                            let row = lines.next().expect("missing stage");
                            let mut fields = row.split_ascii_whitespace();
                            assert_eq!(
                                fields.next().unwrap().parse::<bool>().unwrap(),
                                stage.ntt,
                                "{name} stage {i}"
                            );
                            assert_eq!(
                                fields.next().unwrap().parse::<usize>().unwrap(),
                                stage.queries,
                                "{name} stage {i}"
                            );
                            let tables = fields.map(|x| x.parse::<usize>().unwrap());
                            assert!(tables.eq(stage.tables.iter().copied()), "{name} stage {i}");
                        }
                        assert_eq!(lines.next(), Some("."), "{name}");
                    }
                }
            }
        }
        assert_eq!(lines.next(), None);
    }

    #[test]
    fn shared_query_comparison_includes_low_variables() {
        let w = 8;
        let z = (w, vec![[0u8; 8]; w * w]);
        let q = vec![[z.clone(), z]; 18];
        let mut changed = q.clone();
        changed[0][1].1[63][0] = 1;
        let d = Digest512::default();
        for (q2, same) in [(q.clone(), true), (changed, false)] {
            let encoded = wire((
                d,
                vec![d, d],
                vec![vec![0usize], vec![1usize]],
                vec![vec![q.clone()], vec![q2]],
                vec![vec![vec![vector(w, 1, 2)]]; 2],
            ));
            let parsed = Declaration::read(&mut Bytes(&encoded), true, 6).unwrap();
            assert_eq!(parsed.shared_queries, same);
        }
    }

    #[test]
    fn representatives_are_specific_to_the_direct_lookup() {
        for (lift, len, slot, flag, lookup) in [(true, 36, 16, 34, 2), (false, 39, 13, 27, 3)] {
            let mut roots = distinct(len);
            let before = native_requests(lift, false, 1, 8, &roots).unwrap();
            roots[flag] = roots[2];
            let direct = native_requests(lift, false, 1, 8, &roots).unwrap();
            assert_eq!(direct[lookup].tables.len() + 1, before[lookup].tables.len());
            assert_eq!(
                &direct[lookup].tables[..slot],
                (0..slot).collect::<Vec<_>>()
            );
            assert_eq!(direct[lookup].tables[slot], flag + 1);
            assert_eq!(
                direct[lookup - 1].tables[0],
                slot + if lift { 2 } else { 1 }
            );
            let mut stacked = distinct(if lift { 35 } else { 39 });
            stacked[5] = stacked[0];
            let plan = native_requests(lift, true, 1, 8, &stacked).unwrap();
            assert_eq!(plan[lookup].tables[5], 5);
            assert_eq!(plan[lookup].tables[slot], slot + 1);
        }
    }

    #[test]
    fn check_each_stage_and_the_two_shared_query_counts() {
        for (width, shared) in [(8, 6), (4, 3)] {
            let roots = distinct(54);
            let mut s = Summary {
                lift: true,
                width,
                context: Digest512::default(),
                layouts_ok: true,
                rows: vec![],
                terms: 0,
                requests: native_requests(true, true, 2, width, &roots).unwrap(),
                roots,
            };
            assert!(s.scheduled(true, 2));
            assert_eq!(s.requests.len(), 7);
            assert_eq!(
                s.requests.iter().map(|r| r.queries).collect::<Vec<_>>(),
                [shared, shared, 1, 10, 1, 1, 1]
            );
            assert_eq!(
                s.requests.iter().map(|r| r.ntt).collect::<Vec<_>>(),
                [true, false, false, true, true, true, false]
            );
            assert_eq!(s.requests[3].tables, [16, 35]);
            s.requests.swap(4, 5);
            assert!(!s.scheduled(true, 2));
            s.requests.swap(4, 5);
            s.requests[1].ntt = true;
            assert!(!s.scheduled(true, 2));
            s.requests[1].ntt = false;
            s.requests[3].queries = 11;
            assert!(!s.scheduled(true, 2));
            s.requests[3].queries = 10;
            s.requests[0].tables.swap(0, 1);
            assert!(!s.scheduled(true, 2));
        }
    }

    #[test]
    fn matrix_term_counts_match_the_table_geometry() {
        for gates in [1, 2, 3, 1024] {
            for prefix in [true, false] {
                for lift in [true, false] {
                    let stride = if !lift {
                        26
                    } else if prefix {
                        19
                    } else {
                        20
                    };
                    let count = gates * stride + if lift { 16 } else { 13 };
                    let roots = distinct(count);
                    let plan = native_requests(lift, prefix, gates, 8, &roots).unwrap();
                    let mut seen = vec![false; count];
                    let terms: usize = plan
                        .iter()
                        .flat_map(|r| &r.tables)
                        .map(|&t| {
                            seen[t] = true;
                            if !lift {
                                1
                            } else if !prefix && gates == 1 {
                                if (16..34).contains(&t) { 6 } else { 3 }
                            } else if t >= stride * gates
                                || (16..stride - 2).contains(&(t % stride))
                            {
                                6
                            } else {
                                3
                            }
                        })
                        .sum();
                    assert!(seen.into_iter().all(|b| b));
                    let expected = if !lift {
                        53 * gates + 13
                    } else if prefix {
                        168 * gates + 96
                    } else {
                        174 * gates + 96
                    };
                    assert_eq!(terms, expected);
                }
            }
        }
    }

    #[test]
    fn transform_message_is_required_on_both_paths() {
        let data = statement(8, vec![1], 490);
        let mut d = Declaration::read(&mut Bytes(&data), true, 6).unwrap();
        d.layout(&mut Bytes(&maps(1))).unwrap();
        assert!(d.rows(&mut Bytes(&answers(8))).is_none());
        assert!(d.ntt(&mut Bytes(&wire(vec![None::<u64>]))).is_none());
        assert!(d.finish().is_none());

        // A plain opening bypasses the row layout and high folds.
        let plain = statement_for(11, 8, vec![1], 490);
        let read = || Declaration::read(&mut Bytes(&plain), false, 6).unwrap();
        assert!(read().finish().is_none());
        let ntt = wire(vec![Some(1024u64)]);
        let mut plain = read();
        plain.ntt(&mut Bytes(&ntt)).unwrap();
        assert!(plain.ntt(&mut Bytes(&ntt)).is_none());
        assert!(plain.finish().is_some());
    }

    #[test]
    fn order_matters_even_when_the_row_total_is_unchanged() {
        let mut s = Summary {
            lift: true,
            width: 8,
            context: Digest512::default(),
            roots: vec![],
            layouts_ok: true,
            rows: [vec![3; 16], vec![6; 18], vec![3; 2]].concat(),
            requests: vec![],
            terms: 0,
        };
        assert!(s.ordered(false, 1));
        assert_eq!(s.rows.iter().sum::<usize>(), 162);
        s.rows.swap(18, 34);
        s.rows.swap(19, 35);
        assert_eq!(s.rows.iter().sum::<usize>(), 162);
        assert!(!s.ordered(false, 1));
        s.rows = [vec![3; 16], vec![6; 1], vec![3; 2], vec![6; 16]].concat();
        assert!(s.ordered(true, 1));
        s.rows.swap(18, 34);
        assert!(!s.ordered(true, 1));
        let gate = [vec![3; 16], vec![6; 2], vec![3; 2]].concat();
        s.rows = [gate.clone(), gate, vec![6; 16]].concat();
        assert!(s.ordered(false, 2));
        s.rows.swap(18, 40);
        assert!(!s.ordered(false, 2));
    }

    #[test]
    fn folded_parent_preserves_matrix_order_and_repeated_rows() {
        for w in [4, 8] {
            let ntt = wire(vec![Some(1024u64)]);
            let st = statement(w, vec![1], 490);
            let data = answers(w);
            let m = batch(w, &st, &maps(1), &ntt, &data).unwrap();
            assert_eq!(m.summaries[0].terms, 2);
            assert_eq!(m.summaries[0].rows, [2, 2]);
            for bad in [
                statement(w, vec![1], 491),
                statement(w, vec![2], 490),
                statement(w, vec![0, 0], 490),
                statement(w, vec![1], PRIME),
                st[..st.len() - 1].to_vec(),
            ] {
                assert!(batch(w, &bad, &maps(1), &ntt, &data).is_none());
            }
            for j in [0, 2] {
                assert!(batch(w, &st, &maps(j), &ntt, &data).is_none());
            }
            assert!(batch(w, &st, &maps(1), &wire(vec![Some(512u64)]), &data).is_none());
            let mut bad = data;
            *bad.last_mut().unwrap() = 1;
            bad[4 + 8 * w] ^= 1;
            assert!(batch(w, &st, &maps(1), &ntt, &bad).is_none());
        }
    }

    #[test]
    fn fork_and_gamma_cannot_cross_the_statement_or_row_messages() {
        let mut m = Messages::default();
        let name = b"HasteBoots deferred multi-stage WHIR claims v1";
        let data = statement(8, vec![1], 490);
        assert!(m.append(true, Some(6), name, &data).is_none());
        let mut m = Messages::default();
        m.append(false, Some(6), name, &data).unwrap();
        assert!(m.draw(b"WHIR deferred batch gamma v1").is_none());
        m.draw(b"classical child seed").unwrap();
        assert!(m.draw(b"WHIR deferred batch gamma v1").is_none());
        assert!(
            m.append(true, Some(6), b"LiftWHIR deferred row layouts v1", &maps(1))
                .is_none()
        );
        m.draw(b"typed extension identity").unwrap();
        assert!(m.draw(b"typed extension identity").is_none());
        assert!(m.draw(b"WHIR deferred batch gamma v1").is_none());
    }
}
