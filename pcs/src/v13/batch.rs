//! The auxiliary batch defined by Lean WhirEnvelope.batch at k = 11.
//! Parents supply the roots and representation flags. Multiplicity claims
//! are computed separately from the lookup stage.

use super::body::*;

pub(super) struct Writer(pub(super) Vec<u8>);

impl Writer {
    pub(super) fn number(&mut self, x: u64) {
        let n = match x {
            0..=250 => {
                self.0.push(x as u8);
                return;
            }
            251..=65535 => {
                self.0.push(251);
                2
            }
            65536..=4294967295 => {
                self.0.push(252);
                4
            }
            _ => {
                self.0.push(253);
                8
            }
        };
        self.0.extend_from_slice(&x.to_le_bytes()[..n]);
    }
    fn hash(&mut self, x: &Hash) {
        self.0.extend_from_slice(x);
    }
    pub(super) fn words(&mut self, x: &[u64]) {
        self.number(x.len() as u64);
        for w in x {
            self.0.extend_from_slice(&w.to_le_bytes());
        }
    }
    fn scalars(&mut self, x: &[Scalar]) {
        for s in x {
            self.words(s);
        }
    }
    fn checks(&mut self, x: &[Polynomial]) {
        self.number(x.len() as u64);
        for p in x {
            self.scalars(p);
        }
    }
    fn path(&mut self, nodes: &[Hash]) {
        self.number(nodes.len() as u64);
        for h in nodes {
            self.hash(h);
        }
    }
    fn ext<const N: usize>(&mut self, op: &Opening<N>) {
        self.0.push(1);
        self.number(op.blocks.len() as u64);
        for block in &op.blocks {
            self.number(N as u64);
            self.scalars(block);
        }
        self.path(&op.path);
    }
    fn round<const K: usize>(
        &mut self,
        s: &Stage<K>,
        op: Option<&Opening<8>>,
        next: &[Polynomial],
    ) {
        self.hash(&s.next_root);
        self.words(&s.ood);
        match op {
            None => self.0.push(0),
            Some(op) => self.ext(op),
        }
        self.checks(next);
        self.number(s.nonce);
    }
}

struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (head, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*head)
    }
    fn number(&mut self) -> Option<u64> {
        let (x, min) = match self.take::<1>()?[0] {
            x @ 0..=250 => return Some(x as u64),
            251 => (u16::from_le_bytes(self.take()?) as u64, 251),
            252 => (u32::from_le_bytes(self.take()?) as u64, 65536),
            253 => (u64::from_le_bytes(self.take()?), 4294967296),
            _ => return None,
        };
        (x >= min).then_some(x)
    }
    fn expect(&mut self, n: usize) -> Option<()> {
        (self.number()? == n as u64).then_some(())
    }
    fn array<T, const N: usize>(
        &mut self,
        mut read: impl FnMut(&mut Self) -> Option<T>,
    ) -> Option<[T; N]> {
        let mut cells = [const { None }; N];
        for cell in &mut cells {
            *cell = Some(read(self)?);
        }
        Some(cells.map(Option::unwrap))
    }
    fn list<T>(
        &mut self,
        min: usize,
        mut read: impl FnMut(&mut Self) -> Option<T>,
    ) -> Option<Vec<T>> {
        let n = usize::try_from(self.number()?).ok()?;
        if n > self.0.len() / min {
            return None;
        }
        let mut data = Vec::new();
        data.try_reserve_exact(n).ok()?;
        for _ in 0..n {
            data.push(read(self)?);
        }
        Some(data)
    }
    fn words<const N: usize>(&mut self) -> Option<[u64; N]> {
        self.expect(N)?;
        self.array(|r| Some(u64::from_le_bytes(r.take()?)))
    }
    fn checks<const N: usize>(&mut self) -> Option<[Polynomial; N]> {
        self.expect(N)?;
        self.array(|r| r.array(Self::words))
    }
    fn path(&mut self) -> Option<Vec<Hash>> {
        self.list(64, Self::take)
    }
    fn ext<const N: usize>(&mut self) -> Option<Opening<N>> {
        self.expect(1)?;
        let blocks = self.list(1 + 33 * N, |r| {
            r.expect(N)?;
            r.array(Self::words)
        })?;
        Some(Opening {
            blocks,
            path: self.path()?,
        })
    }
    fn round<const K: usize, const M: usize>(
        &mut self,
        checks: [Polynomial; K],
        opened: bool,
    ) -> Option<(Stage<K>, Option<Opening<8>>, [Polynomial; M])> {
        let next_root = self.take()?;
        let ood = self.words()?;
        let op = if opened {
            Some(self.ext()?)
        } else {
            self.expect(0)?;
            None
        };
        let next = self.checks()?;
        let nonce = self.number()?;
        Some((
            Stage {
                checks,
                next_root,
                ood,
                nonce,
            },
            op,
            next,
        ))
    }
}

impl Body {
    /// Canonical Lean auxiliary batch. The roots come from the finish frame.
    /// The parent supplies flags separately when reading this batch.
    pub fn batch_bytes(&self, roots: &[Hash; 2]) -> Vec<u8> {
        let mut w = Writer(Vec::with_capacity(self.encoded_len() + 512));
        let p = &self.proof;
        let base = &p.first_path;
        for root in roots {
            w.hash(root);
        }
        w.words(&self.gates.y);
        w.number(11);
        for round in &self.gates.polys {
            w.scalars(round);
        }
        w.scalars(&self.gates.sent);
        w.number(12);
        w.scalars(&self.cross);
        w.number(4);
        for group in &self.groups {
            w.hash(&group.tree);
        }
        w.number(4);
        for group in &self.groups {
            w.number(group.slot as u64);
        }
        w.number(4);
        for group in &self.groups {
            w.number(group.count as u64);
        }
        w.number(1);
        w.hash(&self.root);
        w.words(&self.mask);
        w.number(base.masks.len() as u64);
        for block in &base.masks {
            w.words(block);
        }
        w.path(&base.mask_path);
        w.checks(&p.initial.checks);
        w.number(4);
        for row in &base.rows {
            w.number(row.len() as u64);
            for block in row {
                w.words(block);
            }
        }
        w.number(base.paths.len() as u64);
        for path in &base.paths {
            w.path(path);
        }
        w.number(3);
        w.round(&p.initial, None, &p.second.checks);
        w.round(&p.second, Some(&p.second_path), &p.third.checks);
        w.round(
            &p.third,
            Some(&p.third_path),
            std::slice::from_ref(&p.terminal),
        );
        w.number(64);
        w.scalars(&p.last.poly);
        w.ext(&p.last.opening);
        w.number(p.last.nonce);
        w.0
    }

    /// Require the expected roots, exact fixed widths, canonical integer
    /// encodings and complete consumption. This does not authenticate proofs.
    pub fn from_batch_bytes(input: &[u8], roots: &[Hash; 2], flags: u16) -> Option<Self> {
        let mut r = Reader(input);
        if &r.array(Reader::take)? != roots {
            return None;
        }
        let y = r.words()?;
        r.expect(11)?;
        let polys = r.array(|r| r.array(Reader::words))?;
        let sent = r.array(Reader::words)?;
        let gates = Gate { y, polys, sent };
        r.expect(12)?;
        let cross = r.array(Reader::words)?;
        r.expect(4)?;
        let mut groups: [Descriptor; 4] = r.array(|r| {
            Some(Descriptor {
                tree: r.take()?,
                slot: 0,
                count: 0,
            })
        })?;
        r.expect(4)?;
        for group in &mut groups {
            group.slot = u32::try_from(r.number()?).ok()?;
        }
        r.expect(4)?;
        for group in &mut groups {
            group.count = u32::try_from(r.number()?).ok()?;
        }
        r.expect(1)?;
        let root = r.take()?;
        let mask = r.words()?;
        let masks = r.list(129, Reader::words)?;
        let mask_path = r.path()?;
        let checks = r.checks()?;
        r.expect(4)?;
        let rows = r.array(|r| r.list(33, Reader::words))?;
        let paths = r.list(1, Reader::path)?;
        let first_path = Base {
            rows,
            masks,
            paths,
            mask_path,
        };
        r.expect(3)?;
        let (initial, _, checks) = r.round(checks, false)?;
        let (second, second_path, checks) = r.round(checks, true)?;
        let (third, third_path, [terminal]) = r.round(checks, true)?;
        r.expect(64)?;
        let poly = r.array(Reader::words)?;
        let opening = r.ext()?;
        let nonce = r.number()?;
        if !r.0.is_empty() {
            return None;
        }
        let proof = Proof {
            initial,
            second,
            third,
            terminal,
            first_path,
            second_path: second_path?,
            third_path: third_path?,
            last: Final {
                poly,
                nonce,
                opening,
            },
        };
        Some(Self {
            gates,
            cross,
            groups,
            flags,
            root,
            mask,
            proof,
        })
    }
}
