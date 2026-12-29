//! Follow terminal answers up to their use in the sparse declaration.
//! projection.rs checks the matrix query and the extension-field
//! projection of each stacked source.
//! For the direct lookup every alias must give the representative's answer.
use super::{Bytes, Declaration, PRIME, Stage};
use crate::audit::Draw;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tag {
    Relation,
    Hadamard,
    PrefixHadamard,
    Product,
    Digits,
    Inputs,
    Sources,
    Rotation,
    Switching,
    Accumulator,
    Monomial,
    Prefix,
}
use Tag::*;

impl Tag {
    fn read(name: &[u8]) -> Option<Self> {
        Some(match name {
            b"packed relation terminal values" => Relation,
            b"HasteBoots fused Role-0 shared-key hadamard evals v16" => Hadamard,
            b"HasteBoots v17 fused Role-0 shared-key hadamard evals" => PrefixHadamard,
            b"HasteBoots fused Role-2 shared-key product evals v16" => Product,
            b"canonical key-switch virtual input digit evals v16" => Digits,
            b"HasteBoots fused Role-2 virtual input digit evals v16" => Inputs,
            b"Mult-GKR terminal sources v1" => Sources,
            b"HasteBoots fused Role-0 GKR per-gate evals v17-ro" => Rotation,
            b"HasteBoots fused Role-2 GKR per-gate evals v16" => Switching,
            b"virtual-cmux accumulator terminal values v16" => Accumulator,
            b"virtual-cmux monomial terminal values v16" => Monomial,
            b"HasteBoots prefix-acc fused monomial values v17" => Prefix,
            _ => return None,
        })
    }
}

#[derive(Default)]
pub(in crate::audit) struct Record {
    pub(in crate::audit) point: super::projection::Point,
    pub(in crate::audit) product: super::projection::product::Replay,
    equations: Vec<bool>,
    pending: Vec<Vec<u8>>,
    positions: Vec<(Tag, usize)>,
    checked: Vec<bool>,
}

impl Record {
    pub(in crate::audit) fn record(
        &mut self,
        child: bool,
        name: &[u8],
        data: &[u8],
        at: usize,
        busy: bool,
    ) -> Option<()> {
        let Some(tag) = Tag::read(name) else {
            return Some(());
        };
        if busy || child != (tag == Sources) {
            return None;
        }
        self.pending.push(data.to_vec());
        self.positions.push((tag, at));
        Some(())
    }

    pub(in crate::audit) fn bind(&mut self, d: &Declaration) {
        let start = self.positions.len() - self.pending.len();
        let direct = self.positions[start..].iter().any(|x| x.0 == Relation);
        let sources = self.positions[start..]
            .iter()
            .zip(&self.pending)
            .find(|x| x.0.0 == Sources)
            .map(|(_, raw)| raw.as_slice());
        let projected = sources.and_then(|raw| self.point.check(d, direct, raw));
        self.equations.push(
            sources
                .and_then(|raw| self.product.check(d, raw, &self.point))
                .is_some(),
        );
        self.product = Default::default();
        self.point = Default::default();
        let ok =
            projected.is_some() && d.shared_queries && compare(d, direct, &self.pending).is_some();
        self.checked.push(ok);
        self.pending.clear();
    }

    pub(in crate::audit) fn check(
        &self,
        draws: &[Draw],
        prefix: bool,
        gates: usize,
        degree: usize,
    ) {
        let find = |s: &str| {
            draws
                .iter()
                .enumerate()
                .filter_map(|(i, d)| (d.1 == s).then_some(i))
                .collect::<Vec<_>>()
        };
        let seeds = find("classical child seed");
        let ends = find("classical child finish");
        assert_eq!(seeds.len(), 4);
        assert_eq!(ends.len(), 4);
        let direct = !prefix && gates == 1;
        let primary = if direct {
            Relation
        } else if prefix {
            PrefixHadamard
        } else {
            Hadamard
        };
        let bits = degree.next_power_of_two().ilog2() as usize;
        let small = 11 - bits;
        let mut order = vec![(primary, seeds[0]), (Sources, ends[0])];
        if !direct {
            order.push((Rotation, ends[0] + 1));
        }
        if prefix {
            order.push((Prefix, seeds[1] - small));
        } else {
            let n = 21 - bits;
            for g in 0..gates {
                let first = ends[0] + 1 + (2 * n + 1) * g;
                order.push((Accumulator, first + n));
                order.push((Monomial, first + 2 * n + 1));
            }
        }
        order.push((
            if direct { Digits } else { Inputs },
            ends[1] + 1 + small * gates,
        ));
        order.push((if direct { Relation } else { Product }, seeds[2]));
        order.push((Sources, ends[2]));
        if !direct {
            order.push((Switching, ends[2] + 1));
        }
        assert_eq!(self.positions, order, "misplaced terminal answers");
        assert!(self.pending.is_empty() && self.product.is_empty());
        assert_eq!(
            self.equations,
            [true, true],
            "Mult-GKR product or leaf equations"
        );
        assert_eq!(
            self.checked,
            [true, true],
            "terminal answers or shared matrix queries differ from the declaration"
        );
    }
}

// The innermost vector consists of little-endian Goldilocks words.
// Match the framing at each level, including the two-element array
// without a vector length in the accumulator message.
type Column = Vec<Vec<u64>>;
type Row = Vec<u64>;

impl Bytes<'_> {
    fn answer(&mut self, row: &[u64]) -> Option<()> {
        self.expected(row.len())?;
        for word in row {
            // Earlier responses can contain lazy words. WHIR canonicalizes
            // each entry before appending the deferred statement.
            let raw = u64::from_le_bytes(self.take()?);
            (raw % PRIME == *word).then_some(())?;
        }
        Some(())
    }
    fn terminal_column(&mut self, col: &[Row]) -> Option<()> {
        self.expected(col.len())?;
        for row in col {
            self.answer(row)?;
        }
        Some(())
    }
    fn singletons(&mut self, cols: &[Column]) -> Option<()> {
        self.expected(cols.len())?;
        for col in cols {
            let [row] = col.as_slice() else {
                return None;
            };
            self.answer(row)?;
        }
        Some(())
    }
    fn columns(&mut self, cols: &[Column]) -> Option<()> {
        self.expected(cols.len())?;
        for col in cols {
            self.terminal_column(col)?;
        }
        Some(())
    }
    fn by_gate(&mut self, cols: &[Column], gates: usize, n: usize) -> Option<()> {
        (cols.len() == gates * n).then_some(())?;
        self.expected(gates)?;
        for chunk in cols.chunks_exact(n) {
            self.singletons(chunk)?;
        }
        Some(())
    }
}

struct Frames<'a>(std::slice::Iter<'a, Vec<u8>>);

impl Frames<'_> {
    fn next(&mut self, f: impl FnOnce(&mut Bytes<'_>) -> Option<()>) -> Option<()> {
        let mut b = Bytes(self.0.next()?);
        f(&mut b)?;
        b.0.is_empty().then_some(())
    }
}

fn direct_product(b: &mut Bytes<'_>, product: &[Column], key: &[Column]) -> Option<()> {
    (product.len() == key.len() + 1).then_some(())?;
    b.expected(2 * key.len() + 1)?;
    for (p, k) in product.iter().zip(key) {
        b.answer(p.first()?)?;
        b.answer(k.first()?)?;
    }
    b.answer(product.last()?.first()?)
}

fn direct_sources(b: &mut Bytes<'_>, d: &Declaration, s: &Stage) -> Option<()> {
    let (digits, first, flags) = if d.lift { (16, 34, 2) } else { (13, 27, 12) };
    b.expected(digits + flags)?;
    for t in (0..digits).chain(first..first + flags) {
        let root = d.roots.get(t)?;
        let j = s
            .tables
            .iter()
            .position(|&i| d.roots.get(i) == Some(root))?;
        b.answer(s.claims.get(j)?.first()?)?;
    }
    Some(())
}

fn compare(d: &Declaration, direct: bool, frames: &[Vec<u8>]) -> Option<()> {
    let mut input = Frames(frames.iter());
    let prefix = d.lift && d.stages.len() == 7;
    let gates = if d.lift {
        d.stages.first()?.claims.len() / 17
    } else {
        d.stages.len().checked_sub(3)? / 2
    };
    ((1..=1024).contains(&gates) && (!direct || gates == 1 && !prefix)).then_some(())?;
    let cols = |i: usize| d.stages.get(i).map(|s| s.claims.as_slice());
    let mut offset = 0;
    if !d.lift {
        input.next(|b| {
            if !direct {
                b.expected(gates)?;
            }
            for i in 0..gates {
                b.singletons(cols(i)?)?;
            }
            Some(())
        })?;
        offset = gates;
    }
    let prod = cols(offset)?;
    let key = cols(offset + 1)?;
    let lookup = d.stages.get(offset + 2)?;
    let (digits, slots) = if d.lift { (16, 18) } else { (13, 25) };
    if direct {
        input.next(|b| direct_product(b, prod, key))?;
        input.next(|b| direct_sources(b, d, lookup))?;
    } else {
        input.next(|b| {
            b.columns(key)?;
            b.expected(gates)?;
            (prod.len() == gates * (digits + 1)).then_some(())?;
            for group in prod.chunks_exact(digits + 1) {
                b.columns(group)?;
            }
            Some(())
        })?;
        input.next(|b| {
            b.expected(slots)?;
            for _ in 0..slots {
                b.expected(d.width)?;
                b.words(d.width)?;
            }
            Some(())
        })?;
        input.next(|b| b.by_gate(&lookup.claims, gates, slots))?;
    }
    if prefix {
        input.next(|b| {
            b.columns(cols(3)?)?;
            b.by_gate(cols(4)?, gates, 8)?;
            b.by_gate(cols(5)?, gates, 8)
        })?;
    } else if d.lift {
        for g in 0..gates {
            let i = 3 + 5 * g;
            input.next(|b| {
                b.terminal_column(cols(i)?.first()?)?;
                let [a, c] = cols(i + 1)?.first()?.as_slice() else {
                    return None;
                };
                b.answer(a)?;
                b.answer(c)
            })?;
            input.next(|b| {
                b.answer(cols(i + 2)?.first()?.first()?)?;
                b.singletons(cols(i + 3)?)?;
                b.singletons(cols(i + 4)?)
            })?;
        }
    }
    input.0.next().is_none().then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::audit::messages::Digest512;

    fn wire(value: impl serde::Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(value, bincode::config::standard()).unwrap()
    }

    fn answer(i: u64) -> Vec<[u8; 8]> {
        vec![i.to_le_bytes(); 8]
    }

    fn column(i: u64) -> Column {
        vec![vec![i; 8]]
    }

    fn declaration(lift: bool, stages: Vec<Stage>) -> Declaration {
        Declaration {
            lift,
            width: 8,
            context: Digest512::default(),
            roots: vec![Digest512::default(); 39],
            stages,
            layouts: None,
            transforms: false,
            folded: false,
            shared_queries: true,
            lookup_query: Vec::new(),
        }
    }

    #[test]
    fn direct_products_alternate_public_and_witness_values() {
        let prod: Vec<_> = (0..17).map(|i| column(2 * i)).collect();
        let key: Vec<_> = (0..16).map(|i| column(2 * i + 1)).collect();
        let mut v: Vec<_> = (0..33).map(answer).collect();
        let good = |v: &Vec<_>| direct_product(&mut Bytes(&wire(v)), &prod, &key).is_some();
        assert!(good(&v));
        v.swap(8, 9);
        assert!(!good(&v));
        v.swap(8, 9);
        v[32][6][0] ^= 1;
        assert!(!good(&v));
    }

    #[test]
    fn direct_lookup_must_repeat_the_value_of_a_coalesced_source() {
        for (lift, n) in [(true, 18), (false, 25)] {
            let d = declaration(lift, vec![]);
            let s = Stage {
                tables: vec![0],
                claims: vec![column(9)],
                ..Default::default()
            };
            let mut values = vec![answer(9); n];
            assert!(direct_sources(&mut Bytes(&wire(&values)), &d, &s).is_some());
            values[n - 1] = answer(PRIME + 9);
            assert!(direct_sources(&mut Bytes(&wire(&values)), &d, &s).is_some());
            values[n - 1] = answer(PRIME + 8);
            assert!(direct_sources(&mut Bytes(&wire(&values)), &d, &s).is_none());
        }
    }

    #[test]
    fn switching_matches_all_earlier_per_gate_answers() {
        let block = |start: u64, n: u64| Stage {
            claims: (start..start + n).map(column).collect(),
            ..Default::default()
        };
        let d = declaration(
            false,
            vec![
                block(0, 13),
                block(13, 14),
                block(27, 13),
                block(40, 25),
                block(65, 1),
            ],
        );
        let a = |start: u64, n: u64| (start..start + n).map(answer).collect::<Vec<_>>();
        let v = |start: u64, n: u64| a(start, n).into_iter().map(|x| vec![x]).collect::<Vec<_>>();
        let frames = vec![
            wire(vec![a(0, 13)]),
            wire((v(27, 13), vec![v(13, 14)])),
            wire(a(7, 25)),
            wire(vec![a(40, 25)]),
        ];
        assert!(compare(&d, false, &frames).is_some());
        assert!(compare(&d, true, &frames).is_none());
        for i in [0, 1, 3] {
            let mut bad = frames.clone();
            *bad[i].last_mut().unwrap() ^= 1;
            assert!(compare(&d, false, &bad).is_none());
        }
        let mut bad = frames.clone();
        bad[2] = wire(vec![answer(PRIME); 25]);
        assert!(compare(&d, false, &bad).is_some());
        bad[2] = wire(vec![vec![[0u8; 8]; 7]; 25]);
        assert!(compare(&d, false, &bad).is_none());
        for i in 0..4 {
            let mut bad = frames.clone();
            bad[i].push(0);
            assert!(compare(&d, false, &bad).is_none());
        }
    }

    #[test]
    fn terminal_sources_are_only_sent_at_a_child() {
        let mut r = Record::default();
        let name = b"Mult-GKR terminal sources v1";
        assert!(r.record(false, name, &[], 0, false).is_none());
        assert!(r.record(true, name, &[], 0, true).is_none());
        assert!(r.record(true, name, &[], 0, false).is_some());
        assert!(
            r.record(true, b"packed relation terminal values", &[], 0, false)
                .is_none()
        );
        assert_eq!(r.positions, [(Sources, 0)]);
    }
}
