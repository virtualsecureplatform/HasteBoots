//! Preserve gate order between statement normalization, the rotation
//! transcript, and the public ciphertexts passed to key switching.

use super::*;

pub(super) fn collect_statements<P, S, T>(
    pp: &P,
    src: &[S],
    normalize: impl Fn(&P, &S) -> T,
) -> Vec<T> {
    let mut dest = Vec::with_capacity(src.len());
    let mut i = 0;
    while i < src.len() {
        dest.push(normalize(pp, &src[i]));
        i += 1;
    }
    dest
}

pub(super) fn batch_outputs<F>(src: Vec<PublicStatement<F>>) -> (Vec<Vec<F>>, Vec<F>) {
    let mut masks = Vec::with_capacity(src.len());
    let mut bodies = Vec::with_capacity(src.len());
    for s in src {
        masks.push(s.output_a);
        bodies.push(s.output_b);
    }
    (masks, bodies)
}

pub(super) fn prefix_outputs<F>(src: Vec<GeneralPbsStatement<F>>) -> (Vec<Vec<F>>, Vec<F>) {
    let mut masks = Vec::with_capacity(src.len());
    let mut bodies = Vec::with_capacity(src.len());
    for s in src {
        masks.push(s.output_a);
        bodies.push(s.output_b);
    }
    (masks, bodies)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maps_the_submitted_slice_once_in_order() {
        use std::cell::RefCell;

        let seen = RefCell::new(Vec::new());
        let indices = [3, 7, 3, 0, 1];
        let mapped = collect_statements(&5, &indices, |scale, i| {
            seen.borrow_mut().push(*i);
            scale * i
        });
        assert_eq!(*seen.borrow(), indices);
        assert_eq!(mapped, [15, 35, 15, 0, 5]);
    }

    #[test]
    fn both_output_paths_preserve_gate_order_and_raw_words() {
        for gates in [0, 1, 2, 17, 1024] {
            let data: Vec<_> = (0..gates)
                .map(|i| {
                    let row = (0..i % 7)
                        .map(|j| u64::MAX - (8 * i + j))
                        .collect::<Vec<_>>();
                    (row, 37 * i)
                })
                .collect();
            let direct = data
                .iter()
                .map(|(a, b)| PublicStatement {
                    left_a: vec![1],
                    left_b: 2,
                    right_a: vec![3],
                    right_b: 4,
                    output_a: a.clone(),
                    output_b: *b,
                })
                .collect();
            let general = data
                .iter()
                .map(|(a, b)| GeneralPbsStatement {
                    input_a: vec![1],
                    input_b: 2,
                    lut: vec![3],
                    output_a: a.clone(),
                    output_b: *b,
                })
                .collect();
            let refs: Vec<_> = data.iter().map(|(a, _)| a.as_slice()).collect();
            let expected: Vec<_> = data.iter().map(|(_, b)| *b).collect();
            for (masks, bodies) in [batch_outputs(direct), prefix_outputs(general)] {
                assert_eq!(crate::virtual_schedule::accumulator_slices(&masks), refs);
                assert_eq!(bodies, expected);
            }
        }
    }
}
