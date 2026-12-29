//! Independent numerical replay of one non-ZK Mult-GKR child.
//!
//! Read the equations in wire order, using only posted bytes and
//! completed challenge receipts. The declaration consumes the replay
//! together with the terminal projection, before its opening starts.
use super::{Bytes, Declaration, Element, PRIME, Point, accepted};
use crate::audit::messages::lookup::table;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Counts,
    Hash,
    Reciprocal,
    Top,
    Mu,
    Alpha,
    Cubic,
    Rho,
    Children,
}

use Kind::*;

enum Event {
    Posted(Kind, Vec<u8>),
    Drawn(Kind, Vec<u64>),
}

#[derive(Default)]
pub(in crate::audit) struct Replay(Vec<Event>);

impl Replay {
    pub(in crate::audit) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(in crate::audit) fn message(&mut self, label: &[u8], data: &[u8]) {
        let kind = match label {
            b"canonical mult-gkr multiplicities v1" => Counts,
            b"Mult-GKR top evals v1" => Top,
            b"Mult-GKR sumcheck poly v1" => Cubic,
            b"Mult-GKR child evals v1" => Children,
            _ => return,
        };
        self.0.push(Event::Posted(kind, data.to_vec()));
    }

    pub(in crate::audit) fn coin(&mut self, label: &[u8], data: &[u8]) -> Option<()> {
        let kind = match label {
            b"extension tuple hash challenge" => Hash,
            b"extension tuple reciprocal challenge" => Reciprocal,
            b"Mult-GKR layer fold mu" => Mu,
            b"Mult-GKR layer batch alpha" => Alpha,
            b"Mult-GKR sumcheck rho" => Rho,
            _ => return Some(()),
        };
        self.0.push(Event::Drawn(kind, accepted(data)?));
        Some(())
    }

    pub(in crate::audit) fn check(&self, d: &Declaration, raw: &[u8], point: &Point) -> Option<()> {
        let gates = if d.lift {
            d.stages.first()?.tables.len() / 17
        } else {
            d.stages.len().checked_sub(3)? / 2
        };
        (1..=1024).contains(&gates).then_some(())?;
        let height = (if d.lift { 21 } else { 11 }) + gates.next_power_of_two().ilog2() as usize;
        match d.width {
            4 => Reader::<4>(self.0.iter()).verify(d.lift, height, raw, point),
            8 => Reader::<6>(self.0.iter()).verify(d.lift, height, raw, point),
            _ => None,
        }
    }
}

impl<const D: usize> Element<D> {
    fn base(n: u64) -> Self {
        let mut a = Self::ZERO;
        a.0[0] = n % PRIME;
        a
    }

    fn power(mut self, mut n: u32) -> Self {
        let mut product = Self::unit(0);
        while n > 0 {
            if n & 1 == 1 {
                product = product.times(self);
            }
            n >>= 1;
            if n > 0 {
                self = self.times(self);
            }
        }
        product
    }

    fn polynomial(self, coefficients: &[Self]) -> Self {
        coefficients
            .iter()
            .rev()
            .fold(Self::ZERO, |z, &a| self.times(z).plus(a))
    }

    fn equal_bit(self, other: Self) -> Self {
        self.times(other)
            .plus(self.complement().times(other.complement()))
    }
}

impl Bytes<'_> {
    fn extension<const D: usize>(&mut self) -> Option<Element<D>> {
        self.expected(D)?;
        let mut a = Element::<D>::ZERO;
        for x in &mut a.0 {
            *x = u64::from_le_bytes(self.take()?) % PRIME;
        }
        Some(a)
    }

    fn pairs<const D: usize>(&mut self, jobs: usize) -> Option<Vec<[Element<D>; 2]>> {
        self.expected(jobs)?;
        let pairs = (0..jobs)
            .map(|_| Some([self.extension()?, self.extension()?]))
            .collect::<Option<_>>()?;
        self.0.is_empty().then_some(pairs)
    }

    fn sources<const D: usize>(&mut self, rotation: bool) -> Option<Vec<Element<D>>> {
        let count = if rotation { 18 } else { 25 };
        let width = D.next_power_of_two();
        self.expected(count)?;
        let mut sources = Vec::with_capacity(count);
        for _ in 0..count {
            self.expected(width)?;
            let row: Vec<_> = (0..width)
                .map(|_| Some(u64::from_le_bytes(self.take()?)))
                .collect::<Option<_>>()?;
            sources.push(Element::of(&row)?);
        }
        self.0.is_empty().then_some(sources)
    }
}

struct Job<const D: usize> {
    hash: Element<D>,
    shift: Element<D>,
    product: Element<D>,
    slots: Vec<usize>,
}

impl<const D: usize> Job<D> {
    fn leaf(&self, src: &[Element<D>], rotation: bool, job: usize) -> Option<Element<D>> {
        let value = if rotation && job % 9 == 8 {
            // The virtual column is 1020 minus the four high digits plus the borrow.
            let mut v = Element::base(1020).plus(*src.get(16 + job / 9)?);
            for j in 4..8 {
                v = v.plus(Element::base(PRIME - 1).times(*src.get(8 * (job / 9) + j)?));
            }
            v
        } else {
            let tuple = self
                .slots
                .iter()
                .map(|&i| src.get(i).copied())
                .collect::<Option<Vec<_>>>()?;
            self.hash.polynomial(&tuple)
        };
        Some(self.shift.plus(value))
    }
}

struct Reader<'a, const D: usize>(std::slice::Iter<'a, Event>);

impl<'a, const D: usize> Reader<'a, D> {
    fn bytes(&mut self, kind: Kind) -> Option<Bytes<'a>> {
        match self.0.next()? {
            Event::Posted(tag, bytes) if *tag == kind => Some(Bytes(bytes)),
            _ => None,
        }
    }

    fn draw(&mut self, kind: Kind) -> Option<Element<D>> {
        match self.0.next()? {
            Event::Drawn(tag, v) if *tag == kind && v.len() == D => Element::of(v),
            _ => None,
        }
    }

    fn job(&mut self, rotation: bool, i: usize, n: usize, b: &mut Bytes<'_>) -> Option<Job<D>> {
        let (rows, slots) = table(rotation, i)?;
        b.expected(rows.len())?;
        let hash = self.draw(Hash)?;
        let values: Vec<_> = rows
            .iter()
            .map(|x| hash.polynomial(&x.map(Element::<D>::base)[..slots.len()]))
            .collect();
        // Rejection depends on every public tuple, even those with multiplicity zero.
        let shift = loop {
            let r = self.draw(Reciprocal)?;
            if r != Element::ZERO && !values.iter().any(|&t| r.plus(t) == Element::ZERO) {
                break r;
            }
        };
        let mut product = Element::unit(0);
        let mut sum = 0u64;
        for t in values {
            let m = u32::try_from(b.count()?).ok()?;
            sum += u64::from(m);
            if m > 0 {
                product = product.times(shift.plus(t).power(m));
            }
        }
        (sum == 1u64.checked_shl(n.try_into().ok()?)?).then_some(Job {
            hash,
            shift,
            product,
            slots,
        })
    }

    fn verify(&mut self, rotation: bool, n: usize, raw: &[u8], point: &Point) -> Option<()> {
        (n > 0 && n <= 31 && point.coords.len() == n).then_some(())?;
        let count = if rotation { 18 } else { 13 };
        let mut m = self.bytes(Counts)?;
        m.expected(count)?;
        let jobs = (0..count)
            .map(|i| self.job(rotation, i, n, &mut m))
            .collect::<Option<Vec<_>>>()?;
        m.0.is_empty().then_some(())?;
        let mut pairs = self.bytes(Top)?.pairs::<D>(count)?;
        for (job, &[left, right]) in jobs.iter().zip(&pairs) {
            (left.times(right) == job.product).then_some(())?;
        }
        let mut previous = Vec::new();
        let mut rhos = Vec::new();
        for layer in 1..=n {
            let mu = self.draw(Mu)?;
            let folded: Vec<_> = pairs
                .iter()
                .map(|&[a, b]| mu.complement().times(a).plus(mu.times(b)))
                .collect();
            previous.clear();
            previous.push(mu);
            previous.append(&mut rhos);
            if layer == n {
                for (&x, words) in previous.iter().zip(&point.coords) {
                    (words.len() == D && x == Element::of(words)?).then_some(())?;
                }
                let src = Bytes(raw).sources::<D>(rotation)?;
                for (i, job) in jobs.iter().enumerate() {
                    (job.leaf(&src, rotation, i)? == folded[i]).then_some(())?;
                }
                return self.0.next().is_none().then_some(());
            }
            let alpha = self.draw(Alpha)?;
            let mut claim = alpha.polynomial(&folded);
            let mut eq = Element::unit(0);
            for (round, &x) in previous.iter().enumerate() {
                let mut b = self.bytes(Cubic)?;
                b.expected(layer)?;
                b.expected(round)?;
                let [a, b1, c, d] = [
                    b.extension::<D>()?,
                    b.extension()?,
                    b.extension()?,
                    b.extension()?,
                ];
                (b.0.is_empty() && a.plus(a).plus(b1).plus(c).plus(d) == claim).then_some(())?;
                let rho = self.draw(Rho)?;
                claim = rho.polynomial(&[a, b1, c, d]);
                eq = eq.times(x.equal_bit(rho));
                rhos.push(rho);
            }
            let mut children = self.bytes(Children)?;
            children.expected(layer)?;
            pairs = children.pairs(count)?;
            let products: Vec<_> = pairs.iter().map(|&[a, b]| a.times(b)).collect();
            (claim == eq.times(alpha.polynomial(&products))).then_some(())?;
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wire(v: impl serde::Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
    }

    fn coeff<const D: usize>(x: Element<D>) -> Vec<[u8; 8]> {
        x.0.map(u64::to_le_bytes).to_vec()
    }

    fn challenge<const D: usize>(n: u64) -> Element<D> {
        Element::base(n).plus(Element::unit(D - 1))
    }

    // Constant leaves give an explicit product tree. Each round's
    // linear polynomial is scaled by the equality factor for that bit.
    // Adding T(T-1)(T-rho) exercises both upper cubic coefficients.
    fn fixture<const D: usize>(rotation: bool) -> (Replay, Point, Vec<u8>) {
        let mut events = Vec::new();
        let mut counts = Vec::new();
        let mut leaves = Vec::new();
        let mut source = vec![0u64; if rotation { 18 } else { 25 }];
        if rotation {
            source[4] = 7;
            source[12] = 13;
        }
        for i in 0..if rotation { 18 } else { 13 } {
            let (rows, _) = table(rotation, i).unwrap();
            let v = if rotation {
                match i % 9 {
                    4 => source[8 * (i / 9) + 4],
                    8 => 1020 - source[8 * (i / 9) + 4],
                    _ => 0,
                }
            } else {
                0
            };
            let mut m = vec![0u32; rows.len()];
            m[rows.iter().position(|&r| r == [v, 0, 0]).unwrap()] = 8;
            counts.push(m);
            let shift = challenge::<D>(i as u64 + 5);
            leaves.push(shift.plus(Element::base(v)));
            events.push(Event::Drawn(Hash, challenge::<D>(3).0.to_vec()));
            if i == 0 {
                // The first row with value 1 is unused but still forbids -1.
                events.push(Event::Drawn(Reciprocal, vec![0; D]));
                if rotation {
                    events.push(Event::Drawn(
                        Reciprocal,
                        Element::<D>::base(PRIME - 1).0.to_vec(),
                    ));
                }
            }
            events.push(Event::Drawn(Reciprocal, shift.0.to_vec()));
        }
        events.insert(0, Event::Posted(Counts, wire(counts)));
        let pairs = |n| {
            leaves
                .iter()
                .map(|x| {
                    let y = coeff(x.power(n));
                    [y.clone(), y]
                })
                .collect::<Vec<_>>()
        };
        events.push(Event::Posted(Top, wire(pairs(4))));
        let mut point = vec![challenge::<D>(33)];
        events.push(Event::Drawn(Mu, point[0].0.to_vec()));
        let minus = Element::<D>::base(PRIME - 1);
        for layer in 1..3 {
            let alpha = challenge::<D>(91 + layer);
            events.push(Event::Drawn(Alpha, alpha.0.to_vec()));
            let mut claim = Element::ZERO;
            let mut power = Element::unit(0);
            for v in &leaves {
                claim = claim.plus(power.times(v.power(1 << (3 - layer))));
                power = power.times(alpha);
            }
            let mut next = Vec::new();
            for (j, &x) in point.iter().enumerate() {
                let rho = challenge::<D>(43 + j as u64);
                let c0 = claim.times(x.complement());
                let c1 = claim.times(x).plus(minus.times(c0)).plus(rho);
                let c2 = minus.times(rho.plus(Element::unit(0)));
                events.push(Event::Posted(
                    Cubic,
                    wire((layer, j, [c0, c1, c2, Element::unit(0)].map(coeff))),
                ));
                events.push(Event::Drawn(Rho, rho.0.to_vec()));
                claim = claim.times(x.equal_bit(rho));
                next.push(rho);
            }
            events.push(Event::Posted(
                Children,
                wire((layer, pairs(1 << (2 - layer)))),
            ));
            let mu = challenge::<D>(51 + layer);
            events.push(Event::Drawn(Mu, mu.0.to_vec()));
            next.insert(0, mu);
            point = next;
        }
        let raw = wire(
            source
                .into_iter()
                .map(|x| {
                    let mut row = vec![[0u8; 8]; D.next_power_of_two()];
                    row[0] = x.to_le_bytes();
                    row
                })
                .collect::<Vec<_>>(),
        );
        (
            Replay(events),
            Point {
                coords: point.iter().map(|x| x.0.to_vec()).collect(),
            },
            raw,
        )
    }

    #[test]
    fn tree_checks_both_fields_and_both_roles() {
        fn run<const D: usize>(rotation: bool) {
            let (events, mut point, mut raw) = fixture::<D>(rotation);
            let verify =
                |p: &Point, raw: &[u8]| Reader::<D>(events.0.iter()).verify(rotation, 3, raw, p);
            verify(&point, &raw).unwrap();
            raw[2] ^= 1;
            assert!(verify(&point, &raw).is_none());
            raw[2] ^= 1;
            point.coords.swap(0, 1);
            assert!(verify(&point, &raw).is_none());
        }
        for rotation in [true, false] {
            run::<4>(rotation);
            run::<6>(rotation);
        }
    }

    #[test]
    fn rejects_changed_product_cubic_children_and_extra_draw() {
        let (mut events, point, raw) = fixture::<6>(true);
        let verify = |v: &Replay| Reader::<6>(v.0.iter()).verify(true, 3, &raw, &point);
        for tag in [Top, Cubic, Children] {
            let i = events
                .0
                .iter()
                .position(|e| matches!(e,Event::Posted(t,_) if *t==tag))
                .unwrap();
            let flip = |e: &mut Event| {
                if let Event::Posted(_, b) = e {
                    *b.last_mut().unwrap() ^= 1;
                }
            };
            flip(&mut events.0[i]);
            assert!(verify(&events).is_none(), "{tag:?}");
            flip(&mut events.0[i]);
            verify(&events).unwrap();
        }
        // Change a rejection to an accepted candidate. This leaves an
        // unconsumed reciprocal before the next compression challenge.
        events.0[2] = Event::Drawn(Reciprocal, challenge::<6>(7).0.to_vec());
        assert!(verify(&events).is_none());
    }
}
