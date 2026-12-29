//! Cross-check the two public statement frames against the verifier's
//! setup, the selected gate inputs and the authenticated opening roots.
//! Preserve the raw setup bytes. Compare field values as residues.
use super::{Bytes, Digest512, Instance, Table};
use algebra::{Field, Goldilocks as F};
use pcs::utils::hash::{Hash, Shake256Hash};
use snarks::packed_pbs::{
    Statement,
    canonical::classical::{WireRef, WiredProgram},
};

const N: usize = 1024;
const LWE: usize = 728;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Header {
    Direct,
    Fused,
    Prefix,
    Switch,
    BatchSwitch,
    MainBorrow,
    KeyBorrow,
}

use Header::*;

const NAMES: &[(&[u8], Header)] = &[
    (b"HasteBoots Virtual-CMux Role-0 v16", Direct),
    (b"HasteBoots Fused Batched Virtual-CMux Role-0 v16", Fused),
    (b"HasteBoots v17 prefix-acc fused multi-pbs v1", Prefix),
    (b"HasteBoots virtual-input key switch v16", Switch),
    (
        b"HasteBoots Fused Batched Virtual-Input Role-2 v16",
        BatchSwitch,
    ),
    (
        b"packed canonical virtual decomposition pair interior borrow roots v16",
        MainBorrow,
    ),
    (
        b"packed canonical virtual decomposition single interior borrow roots v16",
        KeyBorrow,
    ),
];

#[derive(Default)]
pub(in crate::audit) struct Record {
    frames: Vec<(Header, usize, Vec<u8>)>,
}

pub(crate) fn resolve<'a>(
    program: &'a WiredProgram<F>,
    outputs: &'a [(Vec<F>, F)],
) -> Option<Vec<Statement<'a, F>>> {
    let k = program.gates.len();
    (outputs.len() == k
        && (1..=1024).contains(&k)
        && program
            .inputs
            .iter()
            .chain(outputs)
            .all(|(a, _)| a.len() == LWE)
        && program.outputs.len() == program.output_gates.len())
    .then_some(())?;
    for (expected, &index) in program.outputs.iter().zip(&program.output_gates) {
        (outputs.get(index)? == expected).then_some(())?;
    }
    let mut result = Vec::with_capacity(k);
    for (g, &(x, y)) in program.gates.iter().enumerate() {
        let wire = |index| match index {
            WireRef::ProgramInput(i) => program.inputs.get(i),
            WireRef::GateOutput(i) => outputs[..g].get(i),
        };
        let (left, a) = wire(x)?;
        let (right, b) = wire(y)?;
        let (output, c) = &outputs[g];
        result.push(Statement {
            left_a: left,
            left_b: *a,
            right_a: right,
            right_b: *b,
            output_a: output,
            output_b: *c,
        });
    }
    Some(result)
}

impl<'a> Bytes<'a> {
    fn exact(&mut self, bytes: &[u8]) -> Option<()> {
        self.0 = self.0.strip_prefix(bytes)?;
        Some(())
    }

    fn params(&mut self, values: &[usize]) -> Option<()> {
        for &n in values {
            self.expected(n)?;
        }
        Some(())
    }

    fn contexts(
        &mut self,
        indices: &[usize],
        matrix: &impl Fn(Digest512, usize) -> bool,
    ) -> Option<()> {
        self.expected(indices.len())?;
        for &i in indices {
            matrix(Digest512(self.take()?), i).then_some(())?;
        }
        Some(())
    }

    fn roots_at(&mut self, tables: &[Table], offset: usize, n: usize) -> Option<()> {
        self.expected(n)?;
        for t in tables.get(offset..offset.checked_add(n)?)? {
            (Digest512(self.take()?) == t.bound).then_some(())?;
        }
        Some(())
    }

    fn scalar(&mut self, expected: u64) -> Option<()> {
        (u64::from_le_bytes(self.take()?) % F::MODULUS_VALUE == expected).then_some(())
    }

    fn mask(&mut self, v: &[F]) -> Option<()> {
        (v.len() == LWE).then_some(())?;
        self.expected(LWE)?;
        for &x in v {
            self.scalar(x.value())?;
        }
        Some(())
    }

    fn statement(&mut self, prefix: bool, s: &Statement<'_, F>) -> Option<()> {
        if prefix {
            (s.left_a.len() == LWE && s.right_a.len() == LWE).then_some(())?;
            self.expected(LWE)?;
            for (&x, &y) in s.left_a.iter().zip(s.right_a) {
                self.scalar((x + y).value())?;
            }
            self.scalar((s.left_b + s.right_b).value())?;
            // The audited NAND configuration has LUT stride one.
            self.expected(N)?;
            let low = F::MODULUS_VALUE / 8;
            for i in 0..N {
                self.scalar(if i < 3 * N / 4 {
                    low
                } else {
                    F::MODULUS_VALUE - low
                })?;
            }
        } else {
            self.mask(s.left_a)?;
            self.scalar(s.left_b.value())?;
            self.mask(s.right_a)?;
            self.scalar(s.right_b.value())?;
        }
        self.mask(s.output_a)?;
        self.scalar(s.output_b.value())
    }

    fn handoff(&mut self) -> Option<Vec<u64>> {
        self.expected(2 * N)?;
        (0..2 * N)
            .map(|_| Some(u64::from_le_bytes(self.take()?) % F::MODULUS_VALUE))
            .collect()
    }

    fn shake_suite(&mut self) -> Option<()> {
        let suite = Shake256Hash::SUITE_ID.as_bytes();
        self.expected(suite.len())?;
        self.exact(suite)
    }

    fn verifier_setup(
        &mut self,
        profile: &[u8; 64],
        main: &[Table],
        key: &[Table],
        direct: bool,
        matrix: &impl Fn(Digest512, usize) -> bool,
    ) -> Option<(&'a [u8], &'a [u8])> {
        self.exact(profile)?;
        self.shake_suite()?;
        let inner = self.0;
        self.params(&[N, LWE, 8, 5, 1, 1])?;
        self.roots_at(
            main,
            if direct {
                18
            } else {
                main.len().checked_sub(16)?
            },
            16,
        )?;
        matrix(Digest512(self.take()?), 0).then_some(())?;
        self.params(&[N, LWE, 8])?;
        let switch = self.0;
        self.params(&[N, LWE, 5, 1])?;
        matrix(Digest512(self.take()?), 2).then_some(())?;
        self.roots_at(
            key,
            if direct {
                14
            } else {
                key.len().checked_sub(13)?
            },
            13,
        )?;
        let switch = &switch[..switch.len() - self.0.len()];
        // No additional key-switch table in the rotation tree.
        (self.take::<1>()? == [0] && self.0.is_empty()).then_some((inner, switch))
    }
}

// The direct transcript reveals the borrow digests after the role starts.
// Check their joint commitment with the initially announced coefficients.
fn witness_group(tables: &[Table], early: usize, gap: usize) -> Option<()> {
    let start = early.checked_add(gap)?;
    let tree = tables.first()?.tree;
    let witness = tables.get(..early)?.iter().chain(tables.get(start..)?);
    for (slot, t) in witness.enumerate() {
        (t.tree == tree && t.slot == slot && t.count == tables.len() - gap).then_some(())?;
    }
    Some(())
}

fn borrow_offsets(degree: usize) -> Option<(usize, usize)> {
    let lane_bits = match degree {
        6 => 3,
        4 => 2,
        _ => return None,
    };
    // PackedZero takes variables + 1 draws. Key switching first
    // draws a separate virtual-input query of length variables.
    Some((21 - lane_bits + 1, 2 * (11 - lane_bits) + 1))
}

impl Record {
    pub(in crate::audit) fn append(
        &mut self,
        child: bool,
        name: &[u8],
        data: &[u8],
        at: usize,
    ) -> Option<()> {
        let Some(&(_, kind)) = NAMES.iter().find(|(label, _)| *label == name) else {
            return Some(());
        };
        (!child && self.frames.len() < 4).then_some(())?;
        self.frames.push((kind, at, data.to_vec()));
        Some(())
    }

    // Opt-in public fixture for scripts/HayateStatements.lean. The caller
    // supplies both inputs even in v17, which only transmits their sum.
    // Use the verifier's statement and both authenticated table lists as
    // independent references when Lean decodes the original parent frames.
    pub(in crate::audit) fn fixture(
        &self,
        prefix: bool,
        statements: &[Statement<'_, F>],
        setup: &[u8],
        (profile, header): (&[u8; 64], &[u8]),
        openings: &[Instance],
        rejected: &[usize],
    ) -> Vec<u8> {
        let frames: Vec<_> = self
            .frames
            .iter()
            .map(|(kind, at, data)| {
                let label = NAMES.iter().find(|(_, k)| k == kind).unwrap().0;
                (label, *at, data)
            })
            .collect();
        let gates: Vec<_> = statements
            .iter()
            .map(|x| {
                (
                    (x.left_a, x.left_b),
                    (x.right_a, x.right_b),
                    (x.output_a, x.output_b),
                )
            })
            .collect();
        let roots = |a: &Instance| a.tables.iter().map(|t| t.bound).collect::<Vec<_>>();
        bincode::serde::encode_to_vec(
            (
                b"HayatePQ2",
                prefix,
                statements.len(),
                Digest512(*profile),
                setup,
                frames,
                gates,
                roots(&openings[0]),
                roots(&openings[1]),
                header,
                rejected,
            ),
            bincode::config::standard(),
        )
        .expect("serialize public audit fixture")
    }

    pub(super) fn placed(&self, draws: &[super::Draw]) -> bool {
        let Some((end, _)) = draws
            .iter()
            .enumerate()
            .filter(|(_, d)| d.1 == "classical child finish")
            .nth(1)
        else {
            return false;
        };
        let mut starts = self
            .frames
            .iter()
            .filter_map(|(kind, at, _)| matches!(kind, Switch | BatchSwitch).then_some(*at));
        starts.next() == Some(end + 1) && starts.next().is_none()
    }

    pub(in crate::audit) fn check(
        &self,
        degree: usize,
        prefix: bool,
        statements: &[Statement<'_, F>],
        setup: &[u8],
        profile: &[u8; 64],
        openings: &[Instance],
        matrix: impl Fn(Digest512, usize) -> bool,
    ) -> Option<()> {
        let k = statements.len();
        (1..=1024).contains(&k).then_some(())?;
        let direct = k == 1 && !prefix;
        let (first, second) = borrow_offsets(degree)?;
        let stride = if prefix { 19 } else { 20 };
        let [a, b] = openings else { return None };
        let main = &a.tables;
        let key = &b.tables;
        (a.lift && !b.lift && main.len() == stride * k + 16 && key.len() == 26 * k + 13)
            .then_some(())?;
        if direct {
            witness_group(main, 18, 16)?;
            witness_group(key, 14, 13)?;
        }
        let (inner, ks) = Bytes(setup).verifier_setup(profile, main, key, direct, &matrix)?;
        let (primary, secondary) = match self.frames.as_slice() {
            [
                (Direct, 0, x),
                (MainBorrow, main_at, br),
                (Switch, at, y),
                (KeyBorrow, after, ks),
            ] if direct && *main_at == first && at.checked_add(second) == Some(*after) => {
                let mut m = Bytes(br);
                let mut s = Bytes(ks);
                m.roots_at(main, 34, 2)?;
                s.roots_at(key, 27, 12)?;
                (m.0.is_empty() && s.0.is_empty()).then_some(())?;
                (x, y)
            }
            [(Fused, 0, x), (BatchSwitch, _, y)] if !direct && !prefix => (x, y),
            [(Prefix, 0, x), (BatchSwitch, _, y)] if prefix => (x, y),
            _ => return None,
        };
        let mut m = Bytes(primary);
        m.expected(if prefix { 17 } else { 16 })?;
        if !direct {
            m.expected(k)?;
        }
        m.expected(degree)?;
        m.exact(inner)?;
        m.contexts(
            &[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 3],
            &matrix,
        )?;
        if !direct {
            m.expected(k)?;
        }
        for s in statements {
            m.statement(prefix, s)?;
        }
        if !direct {
            m.expected(k)?;
        }
        for g in 0..k {
            m.roots_at(main, stride * g, 17)?;
        }
        if !prefix {
            if !direct {
                m.expected(k)?;
            }
            for g in 0..k {
                (Digest512(m.take()?) == main[stride * g + 17].bound).then_some(())?;
            }
        }
        if !direct {
            m.expected(k)?;
            for g in 0..k {
                m.roots_at(main, stride * (g + 1) - 2, 2)?;
            }
            m.expected(k)?;
        }
        let mut s = Bytes(secondary);
        if !direct {
            s.expected(k)?;
        }
        s.exact(ks)?;
        s.expected(degree)?;
        s.contexts(&[2, 2, 2, 2, 2, 3], &matrix)?;
        if !direct {
            s.expected(k)?;
        }
        for _ in 0..k {
            (s.handoff()? == m.handoff()?).then_some(())?;
        }
        if !direct {
            s.expected(k)?;
        }
        for x in statements {
            s.mask(x.output_a)?;
        }
        if !direct {
            s.expected(k)?;
        }
        for x in statements {
            s.scalar(x.output_b.value())?;
        }
        if !direct {
            s.expected(k)?;
        }
        for g in 0..k {
            s.roots_at(key, 26 * g, 14)?;
        }
        if !direct {
            s.expected(k)?;
            for g in 0..k {
                s.roots_at(key, 26 * g + 14, 12)?;
            }
        }
        (s.0.is_empty() && m.0.is_empty()).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wire(x: impl serde::Serialize) -> Vec<u8> {
        bincode::serde::encode_to_vec(x, bincode::config::standard()).unwrap()
    }

    #[test]
    fn setup_requires_exact_shake_suite() {
        let valid = wire("shake256-512-v1");
        let mut bytes = Bytes(&valid);
        assert_eq!(bytes.shake_suite(), Some(()));
        assert!(bytes.0.is_empty());
        for refused in ["shake256-256-v1", "blake3-512-v1", "shake256-512-v2", ""] {
            assert_eq!(Bytes(&wire(refused)).shake_suite(), None);
        }
        let mut overlong = vec![251, valid[0], 0];
        overlong.extend_from_slice(&valid[1..]);
        assert_eq!(Bytes(&overlong).shake_suite(), None);
        assert_eq!(Bytes(&valid[..valid.len() - 1]).shake_suite(), None);
    }

    #[test]
    fn direct_frame_offsets_depend_on_lane_width() {
        assert_eq!(borrow_offsets(6), Some((19, 17)));
        assert_eq!(borrow_offsets(4), Some((20, 19)));
        assert_eq!(borrow_offsets(2), None);
    }

    #[test]
    fn delayed_borrows_use_the_initial_witness_group() {
        for (early, keys, late) in [(18, 16, 2), (14, 13, 12)] {
            let first = early + keys;
            let mut tables: Vec<_> = (0..first + late)
                .map(|i| {
                    let key = (early..first).contains(&i);
                    Table {
                        bound: Digest512([i as u8; 64]),
                        tree: Digest512([key as u8; 64]),
                        slot: if key {
                            i - early
                        } else if i < early {
                            i
                        } else {
                            i - keys
                        },
                        count: if key { keys } else { early + late },
                        rows: 1,
                    }
                })
                .collect();
            witness_group(&tables, early, keys).unwrap();
            tables[first].tree = Digest512([4; 64]);
            assert!(witness_group(&tables, early, keys).is_none());
            tables[first].tree = tables[0].tree;
            tables.swap(first, first + 1);
            assert!(witness_group(&tables, early, keys).is_none());
            tables.swap(first, first + 1);
            tables[0].count -= 1;
            assert!(witness_group(&tables, early, keys).is_none());
        }
    }

    #[test]
    fn handoff_checks_both_halves_and_normalizes_representatives() {
        let encode = |v: &[u64]| wire(v.iter().map(|x| x.to_le_bytes()).collect::<Vec<_>>());
        let mut a = vec![0u64; 2 * N];
        a[N - 1] = 13;
        a[N] = 9;
        let source = Bytes(&encode(&a)).handoff().unwrap();
        a[0] = F::MODULUS_VALUE;
        assert_eq!(source, Bytes(&encode(&a)).handoff().unwrap());
        a.swap(N - 1, N);
        assert_ne!(source, Bytes(&encode(&a)).handoff().unwrap());
        a.pop();
        assert!(Bytes(&encode(&a)).handoff().is_none());
    }

    #[test]
    #[ignore = "requires HAYATE_AUDIT_FIXTURES from HayatePlan.lean --suite"]
    fn wired_program_matches_lean() {
        let path = std::env::var_os("HAYATE_AUDIT_FIXTURES").expect("set HAYATE_AUDIT_FIXTURES");
        let all = std::fs::read_to_string(path).expect("read Lean wire bytes");
        let (_, data) = all.split_once("--wires--\n").expect("missing program");
        let lean: Vec<_> = data
            .split_once("--openings--\n")
            .unwrap()
            .0
            .split_whitespace()
            .map(|x| x.parse::<u8>().expect("wired program byte"))
            .collect();

        let cipher = |x| (vec![F::new(x); LWE], F::new(x + 1));
        let outputs = vec![cipher(2), cipher(3)];
        let program = WiredProgram {
            inputs: vec![cipher(1)],
            gates: vec![
                (WireRef::ProgramInput(0), WireRef::ProgramInput(0)),
                (WireRef::GateOutput(0), WireRef::ProgramInput(0)),
            ],
            output_gates: vec![1, 1],
            outputs: vec![cipher(3), cipher(3)],
        };
        let gates = resolve(&program, &outputs).unwrap();
        assert_eq!(gates[1].left_a, outputs[0].0);
        let native = wire((&program, &outputs));
        if native != lean {
            let n = lean.iter().zip(&native).take_while(|(a, b)| a == b).count();
            panic!(
                "wire bytes differ at {n}, lengths {} and {}",
                lean.len(),
                native.len()
            );
        }
    }

    #[test]
    fn wired_statements_follow_only_earlier_outputs() {
        let cipher = |x| (vec![F::new(x); LWE], F::new(x + 1));
        let outputs = vec![cipher(2), cipher(3)];
        let mut program = WiredProgram {
            inputs: vec![cipher(1)],
            gates: vec![
                (WireRef::ProgramInput(0), WireRef::ProgramInput(0)),
                (WireRef::GateOutput(0), WireRef::ProgramInput(0)),
            ],
            output_gates: vec![1],
            outputs: vec![cipher(3)],
        };
        let s = resolve(&program, &outputs).unwrap();
        assert_eq!(s[1].left_a, outputs[0].0);
        assert_eq!(s[1].output_b, outputs[1].1);
        program.gates[0].1 = WireRef::GateOutput(1);
        assert!(resolve(&program, &outputs).is_none());
        program.gates[0].1 = WireRef::GateOutput(0);
        assert!(resolve(&program, &outputs).is_none());
        program.gates[0].1 = WireRef::ProgramInput(0);
        program.output_gates[0] = 0;
        assert!(resolve(&program, &outputs).is_none());
    }

    #[test]
    fn prefix_statement_checks_nand_input_sum_lut_and_output() {
        let a = vec![F::new(4); LWE];
        let b = vec![F::new(7); LWE];
        let c = vec![F::new(9); LWE];
        let s = Statement {
            left_a: &a,
            left_b: F::new(10),
            right_a: &b,
            right_b: F::new(15),
            output_a: &c,
            output_b: F::new(2),
        };
        Bytes(&wire(&s)).statement(false, &s).unwrap();
        let low = F::new(F::MODULUS_VALUE / 8);
        let mut lut = vec![low; N];
        lut[3 * N / 4..].fill(-low);
        let record = |first: u64, lut: &[F], last: u64| {
            wire((vec![F::new(first); LWE], F::new(25), lut, &c, F::new(last)))
        };
        Bytes(&record(11, &lut, 2)).statement(true, &s).unwrap();
        assert!(Bytes(&record(10, &lut, 2)).statement(true, &s).is_none());
        assert!(Bytes(&record(11, &lut, 1)).statement(true, &s).is_none());
        lut[3 * N / 4] = low;
        assert!(Bytes(&record(11, &lut, 2)).statement(true, &s).is_none());
    }
}
