//! Public wiring checks for Protocol 17. Both prover and verifier use this
//! resolver. The extracted proof in FormalProof4FHE uses the same loops and
//! borrowed slices, including the early exits on malformed inputs.
use super::{Statement, WireRef, WiredProgram};

pub(crate) enum WireError {
    Dimension,
    Output,
    Input,
    Forward,
}

fn wire_dimensions<F>(values: &[(Vec<F>, F)], lwe: usize) -> bool {
    let mut j = 0;
    while j < values.len() {
        if values[j].0.len() != lwe {
            break;
        }
        j += 1;
    }
    j == values.len()
}

fn wire_equal<F: PartialEq>(left: &(Vec<F>, F), right: &(Vec<F>, F)) -> bool {
    if left.0.len() != right.0.len() || !left.1.eq(&right.1) {
        return false;
    }
    let mut j = 0;
    while j < left.0.len() {
        if !left.0[j].eq(&right.0[j]) {
            break;
        }
        j += 1;
    }
    j == left.0.len()
}

fn wire_value<'a, F>(
    inputs: &'a [(Vec<F>, F)],
    wires: &'a [(Vec<F>, F)],
    gate: usize,
    which: &WireRef,
) -> Result<&'a (Vec<F>, F), WireError> {
    match which {
        WireRef::ProgramInput(i) if *i < inputs.len() => Ok(&inputs[*i]),
        WireRef::GateOutput(i) if *i < gate => Ok(&wires[*i]),
        WireRef::ProgramInput(_) => Err(WireError::Input),
        WireRef::GateOutput(_) => Err(WireError::Forward),
    }
}

fn wire_public<F: PartialEq>(
    program: &WiredProgram<F>,
    gate_outputs: &[(Vec<F>, F)],
    lwe: usize,
) -> Result<(), WireError> {
    let k = program.gates.len();
    if k == 0
        || gate_outputs.len() != k
        || program.output_gates.len() != program.outputs.len()
        || !wire_dimensions(&program.inputs, lwe)
        || !wire_dimensions(gate_outputs, lwe)
        || !wire_dimensions(&program.outputs, lwe)
    {
        return Err(WireError::Dimension);
    }

    let mut j = 0;
    while j < program.outputs.len() {
        let index = program.output_gates[j];
        if index >= k || !wire_equal(&gate_outputs[index], &program.outputs[j]) {
            break;
        }
        j += 1;
    }
    if j != program.outputs.len() {
        return Err(WireError::Output);
    }
    Ok(())
}

fn wire_statement<'a, F: Copy>(
    program: &'a WiredProgram<F>,
    gate_outputs: &'a [(Vec<F>, F)],
    g: usize,
) -> Result<Statement<'a, F>, WireError> {
    let (wl, wr) = &program.gates[g];
    let left = wire_value(&program.inputs, gate_outputs, g, wl)?;
    let right = wire_value(&program.inputs, gate_outputs, g, wr)?;
    let out = &gate_outputs[g];
    Ok(Statement {
        left_a: &left.0,
        left_b: left.1,
        right_a: &right.0,
        right_b: right.1,
        output_a: &out.0,
        output_b: out.1,
    })
}

struct Wires<'a, F> {
    program: &'a WiredProgram<F>,
    gate_outputs: &'a [(Vec<F>, F)],
}

// Keep the loop generic over the item. A statement borrows the input
// ciphertexts for the lifetime of the program, independent of a call to at.
trait WireReader {
    type Item;
    fn at(&self, gate: usize) -> Result<Self::Item, WireError>;
}

impl<'a, F: Copy> WireReader for Wires<'a, F> {
    type Item = Statement<'a, F>;

    fn at(&self, gate: usize) -> Result<Self::Item, WireError> {
        wire_statement(self.program, self.gate_outputs, gate)
    }
}

fn collect_gates<R: WireReader>(k: usize, reader: R) -> Result<Vec<R::Item>, WireError> {
    let mut values = Vec::with_capacity(k);
    let mut g = 0;
    while g < k {
        values.push(reader.at(g)?);
        g += 1;
    }
    Ok(values)
}

pub(crate) fn validate_and_resolve_wired_statements<'a, F: Copy + PartialEq>(
    program: &'a WiredProgram<F>,
    gate_outputs: &'a [(Vec<F>, F)],
    lwe: usize,
) -> Result<Vec<Statement<'a, F>>, WireError> {
    wire_public(program, gate_outputs, lwe)?;
    collect_gates(
        program.gates.len(),
        Wires {
            program,
            gate_outputs,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use WireRef::{GateOutput, ProgramInput};

    fn sample(i: u8) -> (Vec<u8>, u8) {
        (vec![i, i + 1], i + 2)
    }

    #[test]
    fn all_two_gate_references_are_resolved_in_order() {
        let outputs = [sample(10), sample(20)];
        let mut program = WiredProgram {
            inputs: vec![sample(1), sample(2)],
            gates: Vec::new(),
            output_gates: vec![1, 0, 1],
            outputs: vec![sample(20), sample(10), sample(20)],
        };
        let choices = [
            ProgramInput(0),
            ProgramInput(1),
            ProgramInput(2),
            GateOutput(0),
            GateOutput(1),
            GateOutput(2),
        ];
        for mut n in 0..choices.len().pow(4) {
            let mut next = || {
                let r = choices[n % choices.len()];
                n /= choices.len();
                r
            };
            program.gates = vec![(next(), next()), (next(), next())];
            let expected = |g: usize, r| match r {
                ProgramInput(i) => program.inputs.get(i),
                GateOutput(i) => outputs[..g].get(i),
            };
            let legal = program
                .gates
                .iter()
                .enumerate()
                .all(|(g, &(l, r))| expected(g, l).is_some() && expected(g, r).is_some());
            let result = validate_and_resolve_wired_statements(&program, &outputs, 2);
            assert_eq!(result.is_ok(), legal, "{:?}", program.gates);
            if let Ok(stmts) = result {
                assert_eq!(stmts.len(), 2);
                for (g, s) in stmts.iter().enumerate() {
                    let (l, r) = program.gates[g];
                    let left = expected(g, l).unwrap();
                    let right = expected(g, r).unwrap();
                    assert_eq!((s.left_a, s.left_b), (left.0.as_slice(), left.1));
                    assert_eq!((s.right_a, s.right_b), (right.0.as_slice(), right.1));
                    assert_eq!(
                        (s.output_a, s.output_b),
                        (outputs[g].0.as_slice(), outputs[g].1)
                    );
                }
            }
        }
    }

    #[test]
    fn outputs_and_dimensions_are_checked_even_when_some_wires_are_unused() {
        let mut outputs = vec![sample(3)];
        let mut p = WiredProgram {
            inputs: vec![sample(1), sample(2)],
            gates: vec![(ProgramInput(0), ProgramInput(0))],
            output_gates: vec![],
            outputs: vec![],
        };
        let check = validate_and_resolve_wired_statements;
        assert!(check(&p, &outputs, 2).is_ok());
        assert!(matches!(check(&p, &[], 2), Err(WireError::Dimension)));
        p.output_gates.push(0);
        assert!(matches!(check(&p, &outputs, 2), Err(WireError::Dimension)));
        p.outputs = outputs.clone();
        assert!(check(&p, &outputs, 2).is_ok());
        p.output_gates[0] = usize::MAX;
        assert!(matches!(check(&p, &outputs, 2), Err(WireError::Output)));
        p.output_gates[0] = 0;
        p.outputs[0].1 ^= 1;
        assert!(matches!(check(&p, &outputs, 2), Err(WireError::Output)));
        p.outputs[0].1 ^= 1;
        p.outputs[0].0[1] ^= 1;
        assert!(matches!(check(&p, &outputs, 2), Err(WireError::Output)));
        p.outputs[0].0.pop();
        assert!(matches!(check(&p, &outputs, 2), Err(WireError::Dimension)));
        p.outputs = outputs.clone();
        p.inputs[1].0.clear();
        assert!(matches!(check(&p, &outputs, 2), Err(WireError::Dimension)));
        p.inputs[1] = sample(2);
        outputs[0].0.clear();
        assert!(matches!(check(&p, &outputs, 2), Err(WireError::Dimension)));
        p.gates.clear();
        p.outputs.clear();
        p.output_gates.clear();
        assert!(matches!(check(&p, &[], 2), Err(WireError::Dimension)));
    }
}
