//! Independently read the prover messages used by HayateNativeReader.
//! Only the public tree descriptors, shapes and draw positions survive
//! the check. Field elements remain raw eight-byte words, including lazy
//! representatives. Lengths and ordinal prefixes must be canonical.
#[path = "deferred.rs"]
mod deferred;
#[path = "lookup.rs"]
mod lookup;
#[path = "public.rs"]
pub(super) mod public;
use super::Draw;
use pcs::utils::hash::Digest512;

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (a, b) = self.0.split_at_checked(N)?;
        self.0 = b;
        a.try_into().ok()
    }

    fn count(&mut self) -> Option<usize> {
        let (n, min) = match self.take::<1>()?[0] {
            v @ 0..=250 => (u64::from(v), 0),
            251 => (u64::from(u16::from_le_bytes(self.take()?)), 251),
            252 => (u64::from(u32::from_le_bytes(self.take()?)), 1 << 16),
            253 => (u64::from_le_bytes(self.take()?), 1 << 32),
            _ => return None,
        };
        (n >= min).then_some(())?;
        n.try_into().ok()
    }

    fn expected(&mut self, value: usize) -> Option<()> {
        (self.count()? == value).then_some(())
    }

    fn words(&mut self, n: usize) -> Option<()> {
        self.0 = self.0.get(n.checked_mul(8)?..)?;
        Some(())
    }

    fn elements(&mut self, degree: usize, n: usize) -> Option<()> {
        for _ in 0..n {
            (self.count()? == degree).then_some(())?;
            self.words(degree)?;
        }
        Some(())
    }

    fn counts(&mut self) -> Option<(usize, u64)> {
        let jobs = self.count()?;
        let mut size = None;
        for _ in 0..jobs {
            let entries = self.count()?;
            (entries <= 1024).then_some(())?;
            let mut sum = 0u64;
            for _ in 0..entries {
                sum += u64::from(u32::try_from(self.count()?).ok()?);
            }
            (*size.get_or_insert(sum) == sum).then_some(())?;
        }
        Some((jobs, size?))
    }

    fn digests(&mut self) -> Option<Vec<Digest512>> {
        (0..self.count()?)
            .map(|_| Some(Digest512(self.take()?)))
            .collect()
    }

    fn indices(&mut self, n: usize) -> Option<Vec<usize>> {
        (self.count()? == n).then_some(())?;
        (0..n)
            .map(|_| Some(u32::try_from(self.count()?).ok()? as usize))
            .collect()
    }

    fn rows(&mut self, degree: usize, n: usize) -> Option<Vec<usize>> {
        (self.count()? == n).then_some(())?;
        (0..n)
            .map(|_| {
                let m = self.count()?;
                (m > 0).then_some(())?;
                self.elements(degree, m)?;
                Some(m)
            })
            .collect()
    }

    fn opening(&mut self, degree: usize, lift: bool) -> Option<Instance> {
        let context = Digest512(self.take()?);
        let bound = self.digests()?;
        let n = bound.len();
        let trees = self.digests()?;
        (n > 0 && n == trees.len()).then_some(())?;
        let slots = self.indices(n)?;
        let sizes = self.indices(n)?;
        let rows = if lift {
            self.rows(degree, n)?
        } else {
            (self.count()? == n).then_some(())?;
            self.elements(degree, n)?;
            vec![1; n]
        };
        let mut tables = Vec::with_capacity(n);
        for i in 0..n {
            (slots[i] < sizes[i] && sizes[i] <= n).then_some(())?;
            tables.push(Table {
                bound: bound[i],
                tree: trees[i],
                slot: slots[i],
                count: sizes[i],
                rows: rows[i],
            });
        }
        Some(Instance {
            lift,
            context,
            tables,
        })
    }
}

pub(super) struct Instance {
    pub(super) lift: bool,
    pub(super) context: Digest512,
    pub(super) tables: Vec<Table>,
}

pub(super) struct Table {
    pub(super) bound: Digest512,
    pub(super) tree: Digest512,
    pub(super) slot: usize,
    pub(super) count: usize,
    pub(super) rows: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Message {
    First(usize),
    Round(usize),
    Counts(usize, u64),
    Index(usize),
    Top(usize),
    Cubic(usize, usize),
    Children(usize, usize),
    Declaration(bool),
    Batch(bool),
    Fold(usize),
    Opening(bool),
    Deep(usize),
    Root(usize),
    Ood(usize),
    Quadratic(usize, usize),
    Final,
}

#[derive(Default)]
pub(super) struct Messages {
    pub(super) public: public::Record,
    pending: Option<Message>,
    draws: Vec<Option<Message>>,
    affine: bool,
    pub(super) registries: Vec<lookup::Registry>,
    declaration: Option<deferred::Declaration>,
    terminals: deferred::terminals::Record,
    summaries: Vec<deferred::Summary>,
    pub(super) instances: Vec<Instance>,
}

impl Messages {
    pub(super) fn append(
        &mut self,
        child: bool,
        ext: Option<u64>,
        name: &[u8],
        bytes: &[u8],
    ) -> Option<()> {
        use Message::*;
        self.public.append(child, name, bytes, self.draws.len())?;
        self.terminals.product.message(name, bytes);
        let mut b = Bytes(bytes);
        let degree = || usize::try_from(ext?).ok();
        let msg = match name {
            b"packed zero first message" => {
                let width = b.count()?;
                matches!(width, 4 | 8).then_some(())?;
                for _ in 0..width {
                    let len = b.count()?;
                    (len == 2 * (2 * width - 1) + 1).then_some(())?;
                    b.words(len)?;
                }
                First(width)
            }
            b"packed round" => {
                let len = b.count()?;
                b.words(len)?;
                Round(len)
            }
            b"canonical mult-gkr virtual linear v1" => {
                (!child && !self.affine && self.registries.is_empty() && self.pending.is_none())
                    .then_some(())?;
                b.affine()?;
                self.affine = true;
                return Some(());
            }
            b"canonical mult-gkr extension lookups v1" => {
                (!child && self.affine && self.registries.len() < 2 && self.pending.is_none())
                    .then_some(())?;
                self.registries
                    .push(lookup::Registry::read(&mut b, self.registries.is_empty())?);
                return Some(());
            }
            b"packed canonical backend extension tuple lookup v1" => {
                (!child && self.pending.is_none()).then_some(())?;
                return self.registries.last_mut()?.bind(&mut b);
            }
            b"shared lookup challenge request" => Index(b.count()?),
            b"canonical mult-gkr multiplicities v1" => {
                self.registries.last_mut()?.counts(&mut Bytes(bytes))?;
                let (jobs, size) = b.counts()?;
                Counts(jobs, size)
            }
            b"Mult-GKR top evals v1" => {
                let jobs = b.count()?;
                b.elements(degree()?, jobs.checked_mul(2)?)?;
                Top(jobs)
            }
            b"Mult-GKR sumcheck poly v1" => {
                let cubic = Cubic(b.count()?, b.count()?);
                b.elements(degree()?, 4)?;
                cubic
            }
            b"Mult-GKR child evals v1" => {
                let layer = b.count()?;
                let jobs = b.count()?;
                b.elements(degree()?, jobs.checked_mul(2)?)?;
                Children(layer, jobs)
            }
            b"HasteBoots deferred multi-stage WHIR claims v1" => {
                (self.declaration.is_none() && self.summaries.len() < 2).then_some(())?;
                let lift = self.summaries.is_empty();
                let d = deferred::Declaration::read(&mut b, lift, degree()?)?;
                self.terminals.bind(&d);
                self.declaration = Some(d);
                Declaration(lift)
            }
            b"LiftWHIR deferred row layouts v1"
            | b"WHIR deferred stage virtual NTT v1"
            | b"LiftWHIR deferred row evals v1" => {
                (child && self.pending.is_none() && self.opening_started()).then_some(())?;
                let current = self.declaration.as_mut()?;
                match name {
                    b"LiftWHIR deferred row layouts v1" => current.layout(&mut b)?,
                    b"WHIR deferred stage virtual NTT v1" => current.ntt(&mut b)?,
                    _ => current.rows(&mut b)?,
                }
                return b.0.is_empty().then_some(());
            }
            b"LiftWHIR sparse BatchFold polynomial v1" => {
                let step = b.count()?;
                b.elements(degree()?, 2)?;
                Fold(step)
            }
            b"HasteBoots LiftWHIR multi-root v3" | b"WHIR shared multi-root instance v2" => {
                let lift = name == b"HasteBoots LiftWHIR multi-root v3";
                self.instances.push(b.opening(degree()?, lift)?);
                Opening(lift)
            }
            b"LiftWHIR batch DEEP evals" | b"LiftWHIR batch DEEP evals round 2" => {
                let instance = self.instances.last()?;
                let rows = b.rows(degree()?, instance.tables.len())?;
                (instance.lift && rows.into_iter().eq(instance.tables.iter().map(|t| t.rows)))
                    .then_some(())?;
                Deep(if name.ends_with(b"round 2") { 2 } else { 1 })
            }
            b"WHIR round root v1" => {
                let r = b.count()?;
                b.take::<64>()?;
                Root(r)
            }
            b"WHIR ood eval v1" => {
                let r = b.count()?;
                b.elements(degree()?, 1)?;
                Ood(r)
            }
            b"WHIR sumcheck poly v1" => {
                let quadratic = Quadratic(b.count()?, b.count()?);
                b.elements(degree()?, 3)?;
                quadratic
            }
            b"WHIR final poly v1" => {
                (b.count()? == 64).then_some(())?;
                b.elements(degree()?, 64)?;
                Final
            }
            _ => {
                return self.terminals.record(
                    child,
                    name,
                    bytes,
                    self.draws.len(),
                    self.pending.is_some(),
                );
            }
        };
        let parent = matches!(msg, First(_) | Round(_) | Counts(..) | Declaration(_));
        if parent == child || !b.0.is_empty() || self.pending.is_some() {
            return None;
        }
        self.pending = Some(msg);
        Some(())
    }

    // Each opening starts with a seed, then an empty type declaration.
    // Only then may the child bind its row layout and evaluations.
    fn opening_started(&self) -> bool {
        matches!(
            self.draws.as_slice(),
            [.., Some(Message::Declaration(_)), None]
        )
    }

    pub(super) fn coefficients(&mut self, label: &[u8], words: &[u8]) -> Option<()> {
        self.terminals.product.coin(label, words)?;
        self.terminals.point.draw(label, words)
    }

    pub(super) fn draw(&mut self, label: &[u8]) -> Option<()> {
        if label == b"WHIR deferred batch gamma v1" {
            (self.pending.is_none() && self.opening_started()).then_some(())?;
            let parsed = self.declaration.take()?.finish()?;
            self.pending = Some(Message::Batch(parsed.lift));
            self.summaries.push(parsed);
        } else if self.declaration.is_some() && label == b"typed extension identity" {
            (self.pending.is_none()
                && matches!(self.draws.last(), Some(Some(Message::Declaration(_)))))
            .then_some(())?;
        } else if self.declaration.is_some() {
            (label == b"classical child seed"
                && matches!(self.pending, Some(Message::Declaration(_))))
            .then_some(())?;
        }
        self.draws.push(self.pending.take());
        Some(())
    }

    pub(super) fn matrix_contexts(&self) -> impl Iterator<Item = Digest512> + '_ {
        self.summaries.iter().map(|s| s.context)
    }

    // The ordered draw list was checked independently against the selected
    // profile. Empty slots matter, including retries and child boundaries.
    fn check_positions(&self, draws: &[Draw], gates: usize, degree: usize) {
        use Message::*;
        assert!(self.pending.is_none());
        assert_eq!(self.draws.len(), draws.len());
        let width = match degree {
            6 => 8,
            4 => 4,
            _ => unreachable!(),
        };
        let bits = gates.next_power_of_two().ilog2();
        let mut seeds = 0;
        let mut job = 0;
        let mut layer = 0;
        let mut step = 0;
        let mut fold = 0;
        let mut round = 0;
        let mut first_row = false;
        for (i, ((_, label), &given)) in draws.iter().zip(&self.draws).enumerate() {
            let main = seeds < 3;
            let jobs = if main { 18 } else { 13 };
            let msg = match label.as_str() {
                "packed zero atomic first coins v4" => Some(First(width)),
                "packed independent challenges" => Some(Round(3 * (2 * width - 1) + 1)),
                "classical child seed" => {
                    seeds += 1;
                    job = 0;
                    layer = 0;
                    fold = 0;
                    round = 0;
                    match seeds {
                        1 => Some(Counts(18, 1u64 << (21 + bits))),
                        2 => Some(Declaration(true)),
                        3 => Some(Counts(13, 1u64 << (11 + bits))),
                        4 => Some(Declaration(false)),
                        _ => None,
                    }
                }
                "extension tuple hash challenge" => {
                    job += 1;
                    Some(Index(job - 1))
                }
                "Mult-GKR layer fold mu" => {
                    let msg = if layer == 0 {
                        Top(jobs)
                    } else {
                        Children(layer, jobs)
                    };
                    layer += 1;
                    step = 0;
                    Some(msg)
                }
                "Mult-GKR sumcheck rho" => {
                    let msg = Cubic(layer, step);
                    step += 1;
                    Some(msg)
                }
                "WHIR deferred batch gamma v1" => Some(Batch(main)),
                "LiftWHIR sparse BatchFold variable v1" => {
                    fold += 1;
                    Some(Fold(fold - 1))
                }
                "LiftWHIR batch DEEP alpha" => Some(Opening(true)),
                "LiftWHIR batch DEEP alpha round 2" => {
                    first_row = true;
                    Some(Deep(1))
                }
                "LiftWHIR multi-root row fold r" if first_row => {
                    first_row = false;
                    Some(Deep(2))
                }
                "WHIR shared multi-root eta v1" => Some(Opening(false)),
                "WHIR ood point v1" => {
                    round += 1;
                    step = 0;
                    Some(Root(round))
                }
                "WHIR coset queries v1" => {
                    let depth = if main { 3 } else { 2 };
                    // The last query follows the final polynomial. The
                    // previous query at the same depth follows the OOD claim.
                    let last = round == depth && step != 0;
                    Some(if last { Final } else { Ood(round) })
                }
                "WHIR sumcheck alpha v1" => {
                    let msg = Quadratic(round, step);
                    step += 1;
                    Some(msg)
                }
                _ => None,
            };
            assert_eq!(given, msg, "prover message at verifier draw {i} ({label})");
        }
    }

    pub(super) fn check(&self, draws: &[Draw], prefix: bool, gates: usize, degree: usize) {
        self.check_positions(draws, gates, degree);
        self.terminals.check(draws, prefix, gates, degree);
        assert!(
            self.public.placed(draws),
            "key-switch statement at wrong draw"
        );
        assert_eq!(self.registries.len(), 2);
        assert!(self.registries[0].matches(true, gates, degree));
        assert!(self.registries[1].matches(false, gates, degree));
        assert_eq!(self.instances.len(), 2);
        assert!(self.declaration.is_none());
        assert_eq!(self.summaries.len(), 2);
        for (summary, instance) in self.summaries.iter().zip(&self.instances) {
            assert!(
                summary.scheduled(prefix, gates),
                "deferred table order, query count or transform mismatch"
            );
            assert!(
                summary.ordered(prefix, gates) && summary.matches(instance, gates, degree),
                "deferred statement or opening mismatch"
            );
        }
        let rows = [(if prefix { 60 } else { 66 }) * gates + 96, 26 * gates + 13];
        for (instance, r) in self.instances.iter().zip(rows) {
            assert_eq!(instance.tables.iter().map(|t| t.rows).sum::<usize>(), r);
        }
        eprintln!(
            "audit checked prover messages={}",
            self.draws.iter().flatten().count()
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks, GoldilocksExtension6};

    fn wire(value: impl serde::Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(value, bincode::config::standard()).unwrap()
    }

    #[test]
    fn canonical_counts_and_integer_sums() {
        let mut b = Bytes(&[251, 250, 0]);
        assert!(b.count().is_none());
        for n in [0, 250, 251, 65535, 65536, u32::MAX as u64, 1u64 << 32] {
            assert_eq!(Bytes(&wire(n)).count(), Some(n as usize));
        }
        let good = wire(vec![vec![251u32, 5], vec![1, 2, 253]]);
        assert_eq!(Bytes(&good).counts(), Some((2, 256)));
        for bytes in [
            wire(vec![vec![1u32], vec![2u32]]),
            wire(vec![vec![1u64 << 32]]),
            wire(vec![vec![0u32; 1025]]),
        ] {
            assert!(Bytes(&bytes).counts().is_none());
        }
    }

    #[test]
    fn packed_shape_and_lazy_coefficients() {
        let mut first = wire(vec![vec![Goldilocks::default(); 31]; 8]);
        let read = |data: &[u8]| {
            let mut m = Messages::default();
            m.append(false, None, b"packed zero first message", data)?;
            m.pending
        };
        assert_eq!(first.len(), 1993);
        first[2..10].copy_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(read(&first), Some(Message::First(8)));
        first[1] = 30;
        assert_eq!(read(&first), None);
        first[1] = 31;
        first.push(0);
        assert_eq!(read(&first), None);
    }

    #[test]
    fn exact_cubic_rejects_wrong_stream_length_and_basis() {
        let name = b"Mult-GKR sumcheck poly v1";
        let base = wire((9u64, 3u64, [GoldilocksExtension6::default(); 4]));
        assert_eq!(base.len(), 198);
        let read = |child, data: &[u8]| {
            let mut m = Messages::default();
            m.append(child, Some(6), name, data)?;
            m.pending
        };
        assert_eq!(read(true, &base), Some(Message::Cubic(9, 3)));
        assert_eq!(read(false, &base), None);
        for i in 0..base.len() {
            assert_eq!(read(true, &base[..i]), None);
        }
        for i in 0..4 {
            let mut v = base.clone();
            v[2 + i * 49] = 4;
            assert_eq!(read(true, &v), None);
        }
        let mut v = base.clone();
        v.push(0);
        assert_eq!(read(true, &v), None);
        let mut m = Messages::default();
        m.append(true, Some(6), name, &base).unwrap();
        assert!(m.append(true, Some(6), name, &base).is_none());
    }

    #[test]
    fn order_and_indices_are_both_checked() {
        let draw = |name: &str| {
            (
                crate::audit::Request::Field {
                    coefficients: 6,
                    degree: 6,
                },
                name.to_owned(),
            )
        };
        let draws = [
            draw("Mult-GKR layer fold mu"),
            draw("Mult-GKR layer batch alpha"),
            draw("Mult-GKR sumcheck rho"),
            draw("Mult-GKR layer fold mu"),
        ];
        let mut m = Messages {
            draws: vec![
                Some(Message::Top(18)),
                None,
                Some(Message::Cubic(1, 0)),
                Some(Message::Children(1, 18)),
            ],
            ..Default::default()
        };
        m.check_positions(&draws, 2, 6);
        let rejects = |m: &Messages| {
            assert!(std::panic::catch_unwind(|| m.check_positions(&draws, 2, 6)).is_err());
        };
        m.draws.swap(1, 2);
        rejects(&m);
        m.draws.swap(1, 2);
        for wrong in [
            Message::Cubic(1, 1),
            Message::Cubic(2, 0),
            Message::Cubic(0, 0),
        ] {
            m.draws[2] = Some(wrong);
            rejects(&m);
        }
    }

    #[test]
    fn deep_rows_preserve_table_boundaries() {
        let mut m = Messages::default();
        let d = Digest512::default();
        let x = GoldilocksExtension6::default();
        let lengths = [vec![x], vec![x, x]];
        let data = wire((
            d,
            vec![d, d],
            vec![d, d],
            vec![0u32, 1],
            vec![2u32, 2],
            lengths.to_vec(),
        ));
        m.append(true, Some(6), b"HasteBoots LiftWHIR multi-root v3", &data)
            .unwrap();
        m.draw(b"LiftWHIR batch DEEP alpha").unwrap();
        let name = b"LiftWHIR batch DEEP evals";
        let swapped = wire(vec![vec![x, x], vec![x]]);
        assert!(m.append(true, Some(6), name, &swapped).is_none());
        m.append(true, Some(6), name, &wire(lengths.to_vec()))
            .unwrap();
        assert_eq!(m.pending, Some(Message::Deep(1)));
    }
}
