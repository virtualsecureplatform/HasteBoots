//! Stream masked lookup multiplicities without storing the complete address trace.
use super::{fold::Auxiliary, kernel, veil::ProofCoins};

pub use super::kernel::{rotation_bin, switching_bin};

/// A masked histogram followed by the untouched sampled tail.
pub struct Multiplicity {
    row: Box<Auxiliary>,
    width: usize,
}

impl ProofCoins {
    /// Initialize the registered rotation histogram.
    pub fn rotation_multiplicity(&self) -> Multiplicity {
        Multiplicity::new(
            &self.first,
            &self.stages.veil.auxiliary,
            0,
            kernel::rotation_width(),
        )
    }

    /// Initialize the registered switching histogram.
    pub fn switching_multiplicity(&self) -> Multiplicity {
        Multiplicity::new(
            &self.second,
            &self.stages.veil.auxiliary,
            21504,
            kernel::switching_width(),
        )
    }
}

impl Multiplicity {
    fn new(tail: &Auxiliary, aux: &Auxiliary, offset: usize, width: usize) -> Self {
        let mut row: Box<Auxiliary> = tail
            .as_slice()
            .to_vec()
            .into_boxed_slice()
            .try_into()
            .unwrap();
        kernel::histogram_init(&mut row, aux, offset, width);
        Self { row, width }
    }

    /// Supply one address per active lookup. The address is the distinct
    /// table's base plus the first matching entry index. Repeated requests
    /// for the same table share bins. Any invalid address aborts the row.
    pub fn extend(mut self, bins: &[u16]) -> Option<Self> {
        if kernel::histogram_batch(&mut self.row, self.width, bins) {
            Some(self)
        } else {
            None
        }
    }

    /// Return the masked row after all requests have been counted.
    pub fn finish(self) -> Box<Auxiliary> {
        self.row
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn gate_rounds_match_direct_boolean_suffix_sums() {
        use super::super::fold::{
            Gate, GateExpr, GateTable, gate_bind, gate_initial, gate_next, gate_round, gate_start,
            gate_weights,
        };
        const Q: u128 = 0xffff_ffff_0000_0001;
        let mul = |x: u128, y: u128| (x * y) % Q;
        let scalar = |x: u128| [x as u64, 0, 0, 0];
        let expr = |x| GateExpr {
            constant: scalar(x),
            terms: vec![],
        };
        let gates: Vec<_> = (0..13)
            .map(|j| Gate {
                a: expr(7 + j),
                b: expr(3 + j * j),
                offset: 0,
            })
            .collect();
        let mut aux: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
        let gm = 256;
        for j in 0..34 {
            aux[gm + 4 * j] = (j + 1) as u64;
        }
        let r = std::array::from_fn(|i| scalar(3 + i as u128));
        let mut weights = [[0; 4]; 2048];
        gate_weights(&r, &mut weights);
        let mut table: Box<GateTable> = vec![[[99; 4]; 4]; 2048]
            .into_boxed_slice()
            .try_into()
            .unwrap();
        assert!(!gate_start(&aux, &[], &weights, &mut table));
        assert!(gate_start(&aux, &gates, &weights, &mut table));
        let rho = scalar(17);
        let mut claim = gate_initial(&aux, gm, rho).unwrap();
        let challenge = |i: usize| 19 + i as u128;
        for i in 0..11 {
            let msg = gate_round(&aux, gm, &table, i, rho, claim).unwrap();
            let endpoint = |x| gate_next(&msg, scalar(x))[0] as u128;
            assert_eq!((endpoint(0) + endpoint(1)) % Q, claim[0] as u128);
            for x in 0..4 {
                let mut sum = 0;
                for suffix in 0..(1024usize >> i) {
                    let y: [u128; 11] = std::array::from_fn(|j| {
                        if j < i {
                            challenge(j)
                        } else if j == i {
                            x
                        } else {
                            ((suffix >> (j - i - 1)) & 1) as u128
                        }
                    });
                    let mut equality = 1;
                    let mut mask = 1;
                    for (j, &t) in y.iter().enumerate() {
                        let u = r[j][0] as u128;
                        equality = mul(equality, (mul(Q + 1 - u, Q + 1 - t) + mul(u, t)) % Q);
                        for d in 1..=3 {
                            mask += (1 + 3 * j + d) as u128 * t.pow(d as u32);
                        }
                    }
                    let (mut a, mut b, mut product) = (0, 0, 0);
                    for (j, g) in gates.iter().enumerate() {
                        let w = y.iter().enumerate().fold(1, |w, (k, &t)| {
                            mul(w, if j & (1 << k) == 0 { Q + 1 - t } else { t })
                        });
                        let left = g.a.constant[0] as u128;
                        let right = g.b.constant[0] as u128;
                        a = (a + mul(w, left)) % Q;
                        b = (b + mul(w, right)) % Q;
                        product = (product + mul(w, left * right)) % Q;
                    }
                    sum = (sum + mul(equality, (mul(a, b) + Q - product) % Q) + 17 * mask) % Q;
                }
                assert_eq!(
                    gate_next(&msg, scalar(x)),
                    scalar(sum),
                    "round {i}, point {x}"
                );
            }
            let z = scalar(challenge(i));
            claim = gate_next(&msg, z);
            assert!(gate_bind(&mut table, i, z));
        }
        assert_eq!(gate_round(&aux, gm, &table, 11, rho, claim), None);
        assert!(!gate_bind(&mut table, usize::MAX, rho));
    }

    #[test]
    fn gate_masks_follow_the_running_boolean_claim() {
        use super::super::fold::{gate_initial, gate_message, gate_next};
        const Q: u128 = 0xffff_ffff_0000_0001;
        let mut aux: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
        let gm = 32128;
        for j in 0..34 {
            aux[gm + 4 * j] = (j + 1) as u64;
        }
        let rho = [3, 0, 0, 0];
        let mut claim = gate_initial(&aux, gm, rho).unwrap();
        assert_eq!(claim, [3 * 1024 * (1 + 34 * 35 / 2), 0, 0, 0]);
        let positive = [[13, 0, 0, 0], [29, 0, 0, 0], [37, 0, 0, 0]];
        for i in 0..11 {
            let msg = gate_message(&aux, gm, i, rho, claim, &positive).unwrap();
            let mut boolean = 2 * msg[0][0] as u128;
            for j in 1..4 {
                let v = positive[j - 1][0] + 3 * (1024 >> i) * (3 * i + j + 1) as u64;
                assert_eq!(msg[j], [v, 0, 0, 0]);
                boolean += v as u128;
            }
            assert_eq!(boolean % Q, claim[0] as u128);
            let x = (i + 2) as u64;
            let want = msg
                .iter()
                .enumerate()
                .map(|(j, c)| c[0] as u128 * (x as u128).pow(j as u32))
                .sum::<u128>()
                % Q;
            claim = gate_next(&msg, [x, 0, 0, 0]);
            assert_eq!(claim, [want as u64, 0, 0, 0]);
        }
        assert_eq!(gate_initial(&aux, gm + 1, rho), None);
        assert_eq!(
            gate_message(&aux, usize::MAX, 0, rho, claim, &positive),
            None
        );
        assert_eq!(gate_message(&aux, gm, 11, rho, claim, &positive), None);
    }

    #[test]
    fn terminal_gate_weights_and_openings() {
        use super::super::fold::{Gate, GateExpr, gate_row, gate_sent, gate_weights};
        const Q: u128 = 0xffff_ffff_0000_0001;
        let z = std::array::from_fn(|i| [i as u64 + 2, 0, 0, 0]);
        let mut table = [[u64::MAX; 4]; 2048];
        gate_weights(&z, &mut table);
        for (i, cell) in table.iter().enumerate() {
            let mut w = 1_u128;
            for (j, point) in z.iter().enumerate() {
                let x = point[0] as u128;
                w = w * (if i & (1 << j) == 0 { Q + 1 - x } else { x }) % Q;
            }
            assert_eq!(*cell, [w as u64, 0, 0, 0]);
        }
        let mut aux: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
        let mut row = aux.clone();
        let constant = |x| GateExpr {
            constant: [x, 0, 0, 0],
            terms: vec![],
        };
        let mut gates = Vec::new();
        let mut expected = [[0; 4]; 4];
        for i in 0..3 {
            let a = i as u64 + 7;
            let b = i as u64 + 11;
            let mask = 19 + i as u64;
            aux[4 * i] = mask;
            gates.push(Gate {
                a: constant(a),
                b: constant(b),
                offset: 4 * i,
            });
            for (cell, val) in expected.iter_mut().zip([a, b, a * b + mask, mask]) {
                cell[0] = ((cell[0] as u128 + table[i][0] as u128 * val as u128) % Q) as u64;
            }
        }
        assert!(gate_row(&aux, &gates, &mut row));
        assert_eq!(gate_sent(&aux, &gates, &row, &table), Some(expected));
        // A Boolean point outside the real gates selects the zero extension.
        gate_weights(&[[1, 0, 0, 0]; 11], &mut table);
        assert_eq!(gate_sent(&aux, &gates, &row, &table), Some([[0; 4]; 4]));
        assert_eq!(gate_sent(&aux, &[], &row, &table), None);
        gates[1].offset = 32261;
        assert_eq!(gate_sent(&aux, &gates, &row, &table), None);
        gates[1].offset = 4;
        gates[2].a.terms.push((usize::MAX, [1; 4]));
        assert_eq!(gate_sent(&aux, &gates, &row, &table), None);
    }

    #[test]
    fn gate_claim_uses_last_mask_and_increasing_challenge_powers() {
        use super::super::fold::{Gate, GateExpr, gate_claim};
        const Q: u64 = 0xffff_ffff_0000_0001;
        let mut aux: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
        aux[4..8].copy_from_slice(&[11, 12, 13, 14]);
        aux[32264..32268].copy_from_slice(&[23, 0, 1, 7]);
        let mut out = aux.clone();
        let literal = |x| GateExpr {
            constant: [x, 0, 0, 0],
            terms: vec![],
        };
        let gates = [
            Gate {
                a: literal(2),
                b: literal(3),
                offset: 0,
            },
            Gate {
                a: literal(5),
                b: literal(7),
                offset: 4,
            },
        ];
        let eq = |indices: &[usize]| GateExpr {
            constant: [0; 4],
            terms: indices.iter().map(|&i| (i, [1, 0, 0, 0])).collect(),
        };
        let lin = [0, 0, 0, 1];
        // The constant is pad(4) - blind. The other terms are
        // (6 + 46) X^3 + 12 X^6, with X^4 = 7.
        let equations = [eq(&[0, 4]), eq(&[5])];
        assert_eq!(
            gate_claim(&aux, &gates, &equations, lin, &mut out),
            Some([Q - 12, 12, 96, 59])
        );
        assert_eq!(out[..8], [6, 0, 0, 0, 46, 12, 13, 14]);
        assert_eq!(out[32276..32280], [Q - 58, 0, Q - 1, Q - 7]);
        for (rows, challenge) in [(&equations[..], [0; 4]), (&[][..], lin)] {
            assert_eq!(
                gate_claim(&aux, &gates, rows, challenge, &mut out),
                Some([Q - 12, 12, 12, 7])
            );
        }
        assert_eq!(gate_claim(&aux, &[], &equations, lin, &mut out), None);
        assert_eq!(
            gate_claim(&aux, &gates, &[eq(&[usize::MAX])], lin, &mut out),
            None
        );
    }

    #[test]
    fn raw_gate_products_match_schoolbook() {
        use super::super::fold::{Cell, Gate, GateExpr, raw_gates};
        const Q: u128 = 0xffff_ffff_0000_0001;
        let mut aux: Box<Auxiliary> = (0..32768)
            .map(|j| (Q - 1 - j) as u64)
            .collect::<Vec<_>>()
            .into_boxed_slice()
            .try_into()
            .unwrap();
        let mut out = aux.clone();
        let empty = || GateExpr {
            constant: [0; 4],
            terms: Vec::new(),
        };
        let blank = || Gate {
            a: empty(),
            b: empty(),
            offset: 0,
        };
        assert!(!raw_gates(&aux, &[], &mut out));
        let mut gates = vec![
            Gate {
                a: GateExpr {
                    constant: [1, 2, 3, 4],
                    terms: vec![
                        (0, [3, 5, 7, 11]),
                        (32263, [(Q - 1) as u64; 4]),
                        (0, [1; 4]),
                    ],
                },
                b: GateExpr {
                    constant: [23, 0, 99, 17],
                    terms: vec![(7, [1, 9, 5, 8])],
                },
                offset: 32260,
            },
            blank(),
        ];
        aux[7] = 123;
        let affine = |expr: &GateExpr| -> Cell {
            std::array::from_fn(|j| {
                expr.terms.iter().fold(expr.constant[j], |acc, (i, w)| {
                    ((acc as u128 + aux[*i] as u128 * w[j] as u128) % Q) as u64
                })
            })
        };
        let a = affine(&gates[0].a);
        let b = affine(&gates[0].b);
        let mut want = [0u128; 4];
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                let v = (*x as u128 * *y as u128) % Q;
                want[(i + j) % 4] += if i + j >= 4 { 7 * v } else { v };
            }
        }
        assert!(raw_gates(&aux, &gates, &mut out));
        for j in 0..4 {
            assert_eq!(out[j] as u128, (want[j] + aux[32260 + j] as u128) % Q);
        }
        assert_eq!(out[4..8], aux[..4]);
        assert!(out[8..].iter().all(|&x| x == 0));
        gates[1].offset = usize::MAX;
        assert!(!raw_gates(&aux, &gates, &mut out));
        gates[1].offset = 0;
        gates[1].b.terms.push((32264, [1; 4]));
        assert!(!raw_gates(&aux, &gates, &mut out));
        gates[1] = blank();
        gates.resize_with(8066, blank);
        assert!(raw_gates(&aux, &gates, &mut out));
        assert_eq!(out[32260..32264], aux[..4]);
        assert!(out[32264..].iter().all(|&x| x == 0));
        gates.push(blank());
        assert!(!raw_gates(&aux, &gates, &mut out));
    }

    #[test]
    fn gate_balance_preserves_every_other_word() {
        use super::super::fold::balance_gate;
        const Q: u64 = 0xffff_ffff_0000_0001;
        let mut aux: Box<Auxiliary> = vec![0; 32768].into_boxed_slice().try_into().unwrap();
        let mut gate: Box<Auxiliary> = (0..32768)
            .collect::<Vec<u64>>()
            .into_boxed_slice()
            .try_into()
            .unwrap();
        for (mask, last) in [(0, 0), (32260, 8065)] {
            aux[mask..mask + 4].copy_from_slice(&[0, Q - 1, Q - 2, 42]);
            aux[32264..32268].copy_from_slice(&[Q - 1, 1, Q - 2, 25]);
            gate[4 * last..4 * last + 4].copy_from_slice(&[Q - 1, 0, 3, 17]);
            let mut expected = gate.clone();
            expected[32276..32280].copy_from_slice(&[2, Q - 2, Q - 3, 0]);
            assert!(balance_gate(&aux, &mut gate, mask, last));
            assert_eq!(gate[..], expected[..]);
        }
        let before = gate.clone();
        for (mask, last) in [(32261, 0), (0, 8066), (usize::MAX, 0), (0, usize::MAX)] {
            assert!(!balance_gate(&aux, &mut gate, mask, last));
            assert_eq!(gate[..], before[..]);
        }
    }

    #[test]
    fn registered_matrix_matches_dense_openings_in_wire_order() {
        use super::super::fold::{Cell, lookup_claims, matrix_cross, multiplicity_dot};
        type Column = [Cell; 32768];
        const Q: u64 = 0xffff_ffff_0000_0001;
        let mut state = 101_u64;
        let mut sample = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            state % Q
        };
        let rows: [Box<Auxiliary>; 4] = std::array::from_fn(|_| {
            (0..32768)
                .map(|_| sample())
                .collect::<Vec<_>>()
                .into_boxed_slice()
                .try_into()
                .unwrap()
        });
        let mut cols: [Box<Column>; 4] =
            std::array::from_fn(|_| vec![[0; 4]; 32768].into_boxed_slice().try_into().unwrap());
        for (col, n) in cols.iter_mut().zip([32768, 1534, 255, 32768]) {
            for cell in &mut col[..n] {
                *cell = std::array::from_fn(|_| sample());
            }
        }
        for (i, n, blind) in [(1, 1534, 32268), (2, 255, 32272)] {
            for j in 0..4 {
                cols[i][n + j][j] = 1;
                cols[i][blind + j][j] = 1;
            }
        }
        let br = cols[1][..1534].try_into().unwrap();
        let ks = cols[2][..255].try_into().unwrap();
        let diag = lookup_claims(&rows[1], &rows[2], br, ks);
        let cross = matrix_cross(
            &rows[0], &rows[1], &rows[2], &rows[3], &cols[0], br, ks, &cols[3],
        );
        let mut slot = 0;
        for (i, row) in rows.iter().enumerate() {
            for (j, col) in cols.iter().enumerate() {
                let expected = multiplicity_dot(row, col);
                if i != j {
                    assert_eq!(cross[slot], expected, "row {i}, column {j}");
                    slot += 1;
                } else if i == 1 || i == 2 {
                    assert_eq!(diag[i - 1], expected);
                }
            }
        }
        assert_eq!(slot, 12);
    }

    #[test]
    fn diagonal_claim_includes_the_masked_tail() {
        const Q: u64 = 0xffff_ffff_0000_0001;
        let mut row = Box::new([0; 32768]);
        let mut weights: Box<[[u64; 4]; 32768]> =
            vec![[0; 4]; 32768].into_boxed_slice().try_into().unwrap();
        let mut expected = [0u64; 4];
        for (i, (x, w)) in row.iter_mut().zip(weights.iter_mut()).enumerate() {
            *x = Q - 1 - i as u64;
            *w = [i as u64, Q - 1, (i as u64).pow(4), u64::from(i == 32767)];
            for (a, b) in expected.iter_mut().zip(*w) {
                *a = ((u128::from(*a) + u128::from(*x) * u128::from(b)) % u128::from(Q)) as u64;
            }
        }
        assert_eq!(
            super::super::fold::multiplicity_dot(&row, &weights),
            expected
        );
    }

    #[test]
    fn bin_layout_matches_first_occurrence_of_complete_tables() {
        type Bin = fn(usize, u16) -> Option<u16>;
        for (rotation, heights, width, bin) in [
            (
                true,
                [257, 257, 257, 257, 256, 256, 256, 256, 1021].repeat(2),
                kernel::rotation_width(),
                rotation_bin as Bin,
            ),
            (
                false,
                vec![32, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 31],
                kernel::switching_width(),
                switching_bin,
            ),
        ] {
            let mut distinct: Vec<Vec<Vec<u64>>> = Vec::new();
            for (i, &height) in heights.iter().enumerate() {
                let table = (0..height)
                    .map(|j| {
                        let j = u64::from(j);
                        if rotation {
                            match i % 9 {
                                0..=3 => {
                                    if j < 256 {
                                        vec![j, 0]
                                    } else {
                                        vec![0, 1]
                                    }
                                }
                                4..=7 => vec![j],
                                _ => vec![j + 1],
                            }
                        } else {
                            let digit = (0xffff_ffff_0000_0000u64 >> (5 * i)) & 31;
                            match i {
                                0 => vec![j, u64::from(j > digit)],
                                12 => vec![j / 2, j % 2],
                                _ => vec![j / 2, j % 2, u64::from(j / 2 + j % 2 > digit)],
                            }
                        }
                    })
                    .collect::<Vec<_>>();
                let group = distinct
                    .iter()
                    .position(|t| *t == table)
                    .unwrap_or_else(|| {
                        distinct.push(table);
                        distinct.len() - 1
                    });
                let base: usize = distinct[..group].iter().map(Vec::len).sum();
                for j in 0..height {
                    assert_eq!(bin(i, j), Some(base as u16 + j));
                }
                assert_eq!(bin(i, height), None);
                assert_eq!(bin(i, u16::MAX), None);
            }
            assert_eq!(distinct.iter().map(Vec::len).sum::<usize>(), width);
            assert_eq!(bin(heights.len(), 0), None);
            assert_eq!(bin(usize::MAX, 0), None);
        }
    }

    #[test]
    fn streamed_multiplicity_preserves_absolute_tail_and_shared_bins() {
        let mut coins = ProofCoins::sample(&mut StdRng::seed_from_u64(589)).unwrap();
        const P: u64 = 18446744069414584321;
        coins.stages.veil.auxiliary[0] = P - 1;
        coins.stages.veil.auxiliary[21504] = P - 1;
        for (off, width, tail, build) in [
            (
                0,
                1534,
                &coins.first,
                ProofCoins::rotation_multiplicity as fn(&ProofCoins) -> Multiplicity,
            ),
            (
                21504,
                255,
                &coins.second,
                ProofCoins::switching_multiplicity,
            ),
        ] {
            assert!(build(&coins).extend(&[0, width as u16]).is_none());
            let empty = build(&coins).extend(&[]).unwrap().finish();
            assert_eq!(
                empty[..width],
                coins.stages.veil.auxiliary[off..off + width]
            );
            assert_eq!(empty[width..], tail[width..]);
            let last = (width - 1) as u16;
            let bins = [0, last, 0, 17, 17, 0, last];
            let expected = build(&coins).extend(&bins).unwrap().finish();
            let mut row = build(&coins);
            for chunk in bins.chunks(2) {
                row = row.extend(chunk).unwrap();
            }
            let out = row.finish();
            assert_eq!(out, expected);
            for i in 0..width {
                let count = bins.iter().filter(|&&b| b as usize == i).count() as u64;
                assert_eq!(out[i], (coins.stages.veil.auxiliary[off + i] + count) % P);
            }
            assert_eq!(out[0], 2);
            assert_eq!(out[width..], tail[width..]);
        }
    }
}
