//! Check the ordered public tables, borrow slots, virtual columns and
//! repeated tuple declarations used by HayateRegistryReader. These
//! computations use integer arithmetic independent of the lookup prover.
use super::{Bytes, Digest512};

const P_MINUS_ONE: u64 = 0xffff_ffff_0000_0000;

impl Bytes<'_> {
    fn gold(&mut self, value: u64) -> Option<()> {
        (self.take::<8>()? == value.to_le_bytes()).then_some(())
    }

    fn tuple(&mut self, words: &[u64]) -> Option<()> {
        self.expected(words.len())?;
        for &word in words {
            self.gold(word)?;
        }
        Some(())
    }

    fn column(&mut self, job: usize) -> Option<()> {
        let half = job / 9;
        if job % 9 != 8 {
            return (self.take::<1>()? == [0]).then_some(());
        }
        (self.take::<1>()? == [1]).then_some(())?;
        self.gold(1020)?;
        self.expected(5)?;
        for i in 4..8 {
            self.gold(P_MINUS_ONE)?;
            self.expected(8 * half + i)?;
        }
        self.gold(1)?;
        self.expected(16 + half)
    }

    pub(super) fn affine(&mut self) -> Option<()> {
        self.expected(18)?;
        for i in 0..18 {
            self.column(i)?;
        }
        self.0.is_empty().then_some(())
    }

    // Read the complete config and return the source slot list. The
    // verifier repeats the same config in the backend declaration.
    fn lookup(&mut self, rotation: bool, logical: usize, i: usize) -> Option<Vec<usize>> {
        self.expected(logical)?;
        let (rows, slots) = table(rotation, i)?;
        self.expected(rows.len())?;
        for row in rows {
            self.tuple(&row[..slots.len()])?;
        }
        self.expected(1)?;
        Some(slots)
    }
}

// One public table for both the byte comparisons and the product replay.
// Only the columns indexed by slots are part of the tuple.
pub(super) fn table(rotation: bool, i: usize) -> Option<(Vec<[u64; 3]>, Vec<usize>)> {
    if rotation {
        (i < 18).then_some(())?;
        let h = i / 9;
        let k = i % 9;
        return Some(match k {
            0..=3 => {
                let mut rows: Vec<_> = (0..256).map(|j| [j, 0, 0]).collect();
                rows.push([0, 1, 0]);
                (rows, vec![8 * h + k, 16 + h])
            }
            4..=7 => ((0..256).map(|j| [j, 0, 0]).collect(), vec![8 * h + k]),
            _ => ((1..=1021).map(|j| [j, 0, 0]).collect(), vec![16 + h]),
        });
    }
    (i < 13).then_some(())?;
    let limit = (P_MINUS_ONE >> (5 * i)) & 31;
    let mut rows = Vec::new();
    for digit in 0..32 {
        if i == 0 {
            rows.push([digit, u64::from(digit > limit), 0]);
            continue;
        }
        for borrow in 0..=1 {
            let carry = digit + borrow > limit;
            if i != 12 || !carry {
                rows.push([digit, borrow, u64::from(carry)]);
            }
        }
    }
    let slots = match i {
        0 => vec![0, 13],
        12 => vec![12, 24],
        _ => vec![i, 12 + i, 13 + i],
    };
    Some((rows, slots))
}

pub(in crate::audit) struct Registry {
    rotation: bool,
    logical: usize,
    degree: Option<usize>,
    next: usize,
    counted: bool,
    helper: Option<Digest512>,
    source: Option<Digest512>,
    roots: Vec<Option<Digest512>>,
}

impl Registry {
    pub(super) fn read(b: &mut Bytes<'_>, rotation: bool) -> Option<Self> {
        let jobs = if rotation { 18 } else { 13 };
        b.expected(jobs)?;
        let logical = Bytes(b.0).count()?;
        for i in 0..jobs {
            let slots = b.lookup(rotation, logical, i)?;
            b.expected(slots.len())?;
            for j in slots {
                b.expected(j)?;
            }
        }
        b.0.is_empty().then_some(Self {
            rotation,
            logical,
            degree: None,
            next: 0,
            counted: false,
            helper: None,
            source: None,
            roots: vec![None; if rotation { 18 } else { 25 }],
        })
    }

    fn jobs(&self) -> usize {
        if self.rotation { 18 } else { 13 }
    }

    pub(super) fn bind(&mut self, b: &mut Bytes<'_>) -> Option<()> {
        (self.next < self.jobs() && !self.counted).then_some(())?;
        let slots = b.lookup(self.rotation, self.logical, self.next)?;
        let degree = b.count()?;
        (matches!(degree, 4 | 6) && *self.degree.get_or_insert(degree) == degree).then_some(())?;
        let helper = Digest512(b.take()?);
        (*self.helper.get_or_insert(helper) == helper).then_some(())?;
        b.expected(slots.len())?;
        for j in slots {
            let ctx = Digest512(b.take()?);
            let root = Digest512(b.take()?);
            (*self.source.get_or_insert(ctx) == ctx && *self.roots[j].get_or_insert(root) == root)
                .then_some(())?;
        }
        b.0.is_empty().then_some(())?;
        self.next += 1;
        Some(())
    }

    pub(super) fn counts(&mut self, b: &mut Bytes<'_>) -> Option<()> {
        (self.next == self.jobs() && !self.counted && self.roots.iter().all(Option::is_some))
            .then_some(())?;
        b.expected(self.jobs())?;
        for i in 0..self.jobs() {
            let len = table(self.rotation, i)?.0.len();
            b.expected(len)?;
            for _ in 0..len {
                u32::try_from(b.count()?).ok()?;
            }
        }
        b.0.is_empty().then_some(())?;
        self.counted = true;
        Some(())
    }

    pub(super) fn matches(&self, rotation: bool, gates: usize, degree: usize) -> bool {
        self.counted
            && self.degree == Some(degree)
            && self.rotation == rotation
            && self.logical
                == if rotation {
                    gates.next_power_of_two() << 21
                } else {
                    gates << 11
                }
    }

    pub(in crate::audit) fn header(&self) -> Option<(Digest512, Digest512, Vec<Digest512>)> {
        self.counted.then_some(())?;
        Some((
            self.helper?,
            self.source?,
            self.roots.iter().copied().collect::<Option<_>>()?,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wire(msg: impl serde::Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(msg, bincode::config::standard()).unwrap()
    }

    #[test]
    fn guards_and_virtual_slots_are_canonical() {
        let mut v = vec![None; 18];
        for h in 0..2 {
            let mut terms: Vec<_> = (4..8)
                .map(|i| (P_MINUS_ONE.to_le_bytes(), 8 * h + i))
                .collect();
            terms.push((1u64.to_le_bytes(), 16 + h));
            v[9 * h + 8] = Some((1020u64.to_le_bytes(), terms));
        }
        let ok = wire(&v);
        assert_eq!(ok.len(), 127);
        Bytes(&ok).affine().unwrap();
        for i in 0..ok.len() {
            let mut corrupt = ok.clone();
            corrupt[i] ^= 1;
            assert!(Bytes(&corrupt).affine().is_none());
        }
    }

    #[test]
    fn exact_base_32_tables_and_consistent_borrows() {
        let mut configs = Vec::new();
        let mut multiplicities = Vec::new();
        let mut backends = Vec::new();
        // Base-32 digits of 2^64 - 2^32, least significant first.
        let limits = [0u64, 0, 0, 0, 0, 0, 28, 31, 31, 31, 31, 31, 15];
        let id = |s: usize| Digest512([s as u8; 64]);
        for (i, &limit) in limits.iter().enumerate() {
            let mut table = Vec::new();
            for d in 0..32u64 {
                for c in 0..=1u64 {
                    if (i == 0 && c != 0) || (i == 12 && d + c > limit) {
                        continue;
                    }
                    let mut row = vec![d.to_le_bytes()];
                    if i > 0 {
                        row.push(c.to_le_bytes());
                    }
                    if i < 12 {
                        row.push(u64::from(d + c > limit).to_le_bytes());
                    }
                    table.push(row);
                }
            }
            let mut slots = vec![i];
            if i > 0 {
                slots.push(i + 12);
            }
            if i < 12 {
                slots.push(i + 13);
            }
            let mut counts = vec![0u32; table.len()];
            counts[0] = 8192;
            multiplicities.push(counts);
            let cfg = (6144usize, table, 1usize);
            let pairs: Vec<_> = slots.iter().map(|&s| (id(26), id(s))).collect();
            backends.push(wire((&cfg, 6usize, id(27), pairs)));
            configs.push((cfg, slots));
        }
        let encoded = wire(&configs);
        let read = |b: &[u8]| Registry::read(&mut Bytes(b), false);
        let mut parsed = read(&encoded).unwrap();
        for b in &backends {
            parsed.bind(&mut Bytes(b)).unwrap();
        }
        parsed.counts(&mut Bytes(&wire(&multiplicities))).unwrap();
        assert!(parsed.matches(false, 3, 6));
        assert!(!parsed.matches(false, 4, 6));
        assert_eq!(parsed.header().unwrap().2.len(), 25);

        let mut corrupt = backends[1].clone();
        let borrow = corrupt.len() - 129;
        corrupt[borrow] ^= 1;
        let mut partial = read(&encoded).unwrap();
        partial.bind(&mut Bytes(&backends[0])).unwrap();
        assert!(partial.bind(&mut Bytes(&corrupt)).is_none());

        configs[1].1.swap(1, 2);
        assert!(read(&wire(&configs)).is_none());
        configs[1].1.swap(1, 2);
        configs[6].0.1[57][2] = 0u64.to_le_bytes();
        assert!(read(&wire(&configs)).is_none());
    }
}
