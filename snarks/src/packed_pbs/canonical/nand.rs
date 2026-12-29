//! NAND conversion shared by the Protocol 17 prover and verifier.
//! The dimension check precedes the first read. Keep the lookup table
//! construction and the concrete error type in the caller.
use super::{GeneralPbsStatement, Statement};

pub(crate) fn add_masks<F: Copy + std::ops::Add<Output = F>>(left: &[F], right: &[F]) -> Vec<F> {
    let mut input = Vec::with_capacity(left.len());
    let mut j = 0;
    while j < left.len() {
        input.push(left[j] + right[j]);
        j += 1;
    }
    input
}

pub(crate) fn nand_gate<F: Copy + std::ops::Add<Output = F>, E>(
    lwe: usize,
    s: &Statement<'_, F>,
    lut: impl FnOnce() -> Result<Vec<F>, E>,
    dimension_error: impl FnOnce() -> E,
) -> Result<GeneralPbsStatement<F>, E> {
    if s.left_a.len() != lwe || s.right_a.len() != lwe || s.output_a.len() != lwe {
        return Err(dimension_error());
    }
    let input_a = add_masks(s.left_a, s.right_a);
    let lut = lut()?;
    Ok(GeneralPbsStatement {
        input_a,
        input_b: s.left_b + s.right_b,
        lut,
        output_a: s.output_a.to_vec(),
        output_b: s.output_b,
    })
}

pub(crate) fn nand_statements<C, S, T, E>(
    cfg: &C,
    statements: &[S],
    convert: impl Fn(&C, &S) -> Result<T, E>,
) -> Result<Vec<T>, E> {
    let mut values = Vec::with_capacity(statements.len());
    let mut i = 0;
    while i < statements.len() {
        values.push(convert(cfg, &statements[i])?);
        i += 1;
    }
    Ok(values)
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Field, Goldilocks as F};

    #[test]
    fn nand_preserves_outputs_and_adds_modulo_p() {
        let p = F::MODULUS_VALUE;
        let left = [F::new(p - 1), F::new(p), F::new(u64::MAX)];
        let right = [F::new(1), F::new(u64::MAX), F::new(u64::MAX)];
        let s = Statement {
            left_a: &left,
            left_b: left[2],
            right_a: &right,
            right_b: right[1],
            output_a: &left,
            output_b: left[1],
        };
        let result = nand_gate(3, &s, || Ok(vec![F::new(17)]), || ()).unwrap();
        for i in 0..3 {
            let sum = u128::from(left[i].value()) + u128::from(right[i].value());
            assert_eq!(u128::from(result.input_a[i].value()), sum % u128::from(p));
        }
        assert_eq!(result.input_b, result.input_a[2]);
        assert_eq!(result.output_a, left);
        assert_eq!(result.output_b, left[1]);
        assert_eq!(result.lut, [F::new(17)]);
        assert!(nand_gate(2, &s, || unreachable!(), || ()).is_err());
        assert!(nand_gate(3, &s, || Err("lut"), || "size").is_err());
    }

    #[test]
    fn nand_converts_every_statement_in_order_and_stops_on_error() {
        let map = |c: &usize, s: &usize| if *s == 0 { Err(()) } else { Ok(c + s) };
        assert_eq!(
            nand_statements(&9, &[3, 1, 3, 2], map),
            Ok(vec![12, 10, 12, 11])
        );
        assert_eq!(nand_statements(&9, &[], map), Ok(vec![]));
        assert_eq!(nand_statements(&9, &[1, 0, usize::MAX], map), Err(()));
    }
}
