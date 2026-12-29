//! Recover the terminal GKR point from the accepted reader words.
//! Reconstruct every WHIR matrix at the local point, then project
//! the per-gate evaluations onto the child terminal values.
//! This calculation uses the binomial basis checked in chronology.rs.
#[path = "product.rs"]
pub(in crate::audit) mod product;
use super::{Bytes, Declaration, PRIME};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Element<const D: usize>([u64; D]);

impl<const D: usize> Element<D> {
    const ZERO: Self = Self([0; D]);

    fn unit(i: usize) -> Self {
        let mut v = Self::ZERO;
        if i < D {
            v.0[i] = 1;
        }
        v
    }

    fn of(v: &[u64]) -> Option<Self> {
        if v.get(D..)?.iter().any(|&x| x % PRIME != 0) {
            return None;
        }
        Some(Self(std::array::from_fn(|i| v[i] % PRIME)))
    }

    fn coefficient(self, i: usize) -> u64 {
        self.0.get(i).copied().unwrap_or(0)
    }

    fn plus(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| {
            ((u128::from(self.0[i]) + u128::from(rhs.0[i])) % u128::from(PRIME)) as u64
        }))
    }

    fn complement(self) -> Self {
        let one = Self::unit(0);
        Self(std::array::from_fn(|i| {
            (PRIME + one.0[i] - self.0[i]) % PRIME
        }))
    }

    fn times(self, rhs: Self) -> Self {
        let mut out = [0u128; D];
        let p = u128::from(PRIME);
        for (i, &x) in self.0.iter().enumerate() {
            for (j, &y) in rhs.0.iter().enumerate() {
                let q = u128::from(x) * u128::from(y) % p;
                out[(i + j) % D] += if i + j < D { q } else { 7 * q };
            }
        }
        Self(out.map(|x| (x % p) as u64))
    }

    fn weight(point: &[Self], index: usize) -> Self {
        point
            .iter()
            .enumerate()
            .fold(Self::unit(0), |w, (bit, &x)| {
                w.times(if (index >> bit) & 1 == 0 {
                    x.complement()
                } else {
                    x
                })
            })
    }
}

fn accepted(bytes: &[u8]) -> Option<Vec<u64>> {
    let mut raw = bytes.chunks_exact(8);
    let words: Vec<_> = raw
        .by_ref()
        .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
        .filter(|x| *x < PRIME)
        .collect();
    (raw.remainder().is_empty() && matches!(words.len(), 4 | 6)).then_some(())?;
    Some(words)
}

// GKR places the new layer fold coin before the layer's sumcheck coins.
// A receipt covers all rejected candidates as well as the accepted ones.
#[derive(Default)]
pub(in crate::audit) struct Point {
    coords: Vec<Vec<u64>>,
}

impl Point {
    pub(in crate::audit) fn draw(&mut self, label: &[u8], bytes: &[u8]) -> Option<()> {
        match label {
            b"Mult-GKR layer batch alpha" => {
                self.coords.clear();
                return Some(());
            }
            b"Mult-GKR sumcheck rho" | b"Mult-GKR layer fold mu" => {}
            _ => return Some(()),
        }
        let words = accepted(bytes)?;
        if label == b"Mult-GKR layer fold mu" {
            self.coords.insert(0, words);
        } else {
            self.coords.push(words);
        }
        Some(())
    }

    pub(super) fn check(&self, d: &Declaration, direct: bool, raw: &[u8]) -> Option<()> {
        match d.width {
            4 => self.lookup::<4>(d, direct, raw),
            8 => self.lookup::<6>(d, direct, raw),
            _ => None,
        }
    }

    fn lookup<const D: usize>(&self, d: &Declaration, direct: bool, raw: &[u8]) -> Option<()> {
        let k = if d.lift {
            d.stages.first()?.tables.len() / 17
        } else {
            d.stages.len().checked_sub(3)? / 2
        };
        (1..=1024).contains(&k).then_some(())?;
        let (vars, split, slots, stage) = if d.lift {
            (21, 10, 18, 2)
        } else {
            (11, 11, 25, k + 2)
        };
        let ell = k.next_power_of_two().ilog2() as usize;
        let mut point = self
            .coords
            .iter()
            .map(|x| {
                (x.len() == D).then_some(())?;
                Element::<D>::of(x)
            })
            .collect::<Option<Vec<_>>>()?;
        (point.len() == vars + ell).then_some(())?;
        let gate: Vec<_> = point.drain(split..split + ell).collect();
        scalar_query(d.width, &point, &d.lookup_query)?;
        let claims = &d.stages.get(stage)?.claims;
        let mut child = Bytes(raw);
        child.expected(slots)?;
        let weights: Vec<_> = (0..k).map(|g| Element::<D>::weight(&gate, g)).collect();
        for j in 0..slots {
            child.expected(d.width)?;
            let values = (0..d.width)
                .map(|_| Some(u64::from_le_bytes(child.take()?)))
                .collect::<Option<Vec<_>>>()?;
            let target = Element::of(&values)?;
            // Direct aliases are compared individually in terminals.rs.
            if !direct {
                let mut sum = Element::ZERO;
                for (g, &weight) in weights.iter().enumerate() {
                    let [row] = claims.get(g * slots + j)?.as_slice() else {
                        return None;
                    };
                    sum = sum.plus(weight.times(Element::of(row)?));
                }
                (sum == target).then_some(())?;
            }
        }
        child.0.is_empty().then_some(())
    }
}

fn scalar_query<const D: usize>(width: usize, point: &[Element<D>], raw: &[u8]) -> Option<()> {
    let lane_bits = width.ilog2() as usize;
    let (lanes, tail) = point.split_at_checked(lane_bits)?;
    let mut data = Bytes(raw);
    data.expected(1)?;
    data.expected(tail.len())?;
    for (i, &x) in tail.iter().enumerate() {
        for scale in [x.complement(), x] {
            let matrix = data.matrix(width)?;
            for col in 0..width {
                // The lane selection is on the right of the first pair.
                let input = if i == 0 {
                    Element::weight(lanes, col)
                } else {
                    Element::unit(col)
                };
                let output = scale.times(input);
                for row in 0..width {
                    (matrix[row * width + col] == output.coefficient(row)).then_some(())?;
                }
            }
        }
    }
    data.0.is_empty().then_some(())
}

#[cfg(test)]
mod tests {
    use super::super::Stage;
    use super::*;
    use crate::audit::messages::Digest512;
    use crate::{AbstractExtensionField, E4, E6, F, Field};

    fn wire(v: impl serde::Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
    }

    fn native<E: AbstractExtensionField<F>>(point: &[Vec<u64>], w: usize) -> Vec<u8> {
        let p: Vec<E> = point
            .iter()
            .map(|v| E::from_base_slice(&v.iter().copied().map(F::new).collect::<Vec<_>>()))
            .collect();
        let q = snarks::packed_extension::scalar_query::<F, E>(p.len() - w.ilog2() as usize, w, &p)
            .unwrap();
        let pairs: Vec<_> = q
            .query
            .iter()
            .map(|m| m.canonical_pair(w).unwrap())
            .collect();
        wire(vec![pairs])
    }

    #[test]
    fn binomial_columns_and_first_lane_map_match_native_queries() {
        fn run<const D: usize, E: AbstractExtensionField<F>>(w: usize) {
            let p: Vec<Vec<_>> = (0..11)
                .map(|i| (0..D).map(|j| (i * D + j + 1) as u64).collect())
                .collect();
            let flat: Vec<_> = p.iter().map(|v| Element::<D>::of(v).unwrap()).collect();
            let mut encoded = native::<E>(&p, w);
            assert!(scalar_query(w, &flat, &encoded).is_some());
            encoded[4] ^= 1;
            assert!(scalar_query(w, &flat, &encoded).is_none());
            encoded[4] ^= 1;
            *encoded.last_mut().unwrap() ^= 1;
            assert!(scalar_query(w, &flat, &encoded).is_none());
        }
        run::<4, E4>(4);
        run::<6, E6>(8);
    }

    #[test]
    fn the_last_fold_precedes_the_last_rhos_and_skips_rejected_words() {
        let mut p = Point::default();
        let words = |n: u64| {
            (0..6)
                .map(|i| n + i)
                .flat_map(u64::to_le_bytes)
                .collect::<Vec<_>>()
        };
        let mu = b"Mult-GKR layer fold mu";
        let rho = b"Mult-GKR sumcheck rho";
        p.draw(mu, &words(7)).unwrap();
        p.draw(b"Mult-GKR layer batch alpha", &words(9)).unwrap();
        let raw = [PRIME.to_le_bytes().as_slice(), &words(10)].concat();
        p.draw(rho, &raw).unwrap();
        p.draw(rho, &words(20)).unwrap();
        p.draw(mu, &words(30)).unwrap();
        assert_eq!(
            p.coords.iter().map(|x| x[0]).collect::<Vec<_>>(),
            [30, 10, 20]
        );
        assert!(p.draw(mu, &raw[..7]).is_none());
        assert!(p.draw(rho, &raw[8..48]).is_none());
    }

    #[test]
    fn gate_weights_use_only_real_gates_and_remove_the_correct_two_bits() {
        let value = |x| vec![x, 0, 0, 0, 0, 0, 0, 0];
        for lift in [true, false] {
            let (n, split, slots, s) = if lift {
                (21, 10, 18, 2)
            } else {
                (11, 11, 25, 5)
            };
            let local: Vec<Vec<_>> = (0..n).map(|i| vec![i as u64 + 5; 6]).collect();
            let mut p = Point {
                coords: local.clone(),
            };
            for (i, x) in [2, 3].into_iter().enumerate() {
                p.coords.insert(split + i, value(x)[..6].to_vec());
            }
            let mut stages: Vec<_> = (0..if lift { 7 } else { 9 })
                .map(|_| Stage::default())
                .collect();
            if lift {
                stages[0].tables = vec![0; 3 * 17];
            }
            stages[s].claims = (0..3 * slots)
                .map(|i| vec![value(12 + (i / slots) as u64)])
                .collect();
            let mut d = Declaration {
                lift,
                width: 8,
                context: Digest512::default(),
                roots: vec![],
                stages,
                layouts: None,
                transforms: false,
                folded: false,
                shared_queries: true,
                lookup_query: native::<E6>(&local, 8),
            };
            // (1-2)(1-3)*12 + 2*(1-3)*13 + (1-2)*3*14 = -70.
            let child = wire(vec![
                value(PRIME - 70)
                    .into_iter()
                    .map(u64::to_le_bytes)
                    .collect::<Vec<_>>();
                slots
            ]);
            assert!(p.check(&d, false, &child).is_some());
            p.coords.swap(split, split + 1);
            assert!(p.check(&d, false, &child).is_none());
            p.coords.swap(split, split + 1);
            d.stages[s].claims[slots][0][0] += 1;
            assert!(p.check(&d, false, &child).is_none());
            d.stages[s].claims[slots][0][0] -= 1;
            d.stages[s].claims[0][0][6] = 1;
            assert!(p.check(&d, false, &child).is_none());
        }
    }
}
