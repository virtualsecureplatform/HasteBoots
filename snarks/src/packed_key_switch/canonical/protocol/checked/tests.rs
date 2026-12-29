use super::*;
use algebra::Goldilocks as F;
use serde::Serialize;

fn encoded(v: &impl Serialize) -> Vec<u8> {
    bincode::serde::encode_to_vec(v, bincode::config::standard()).unwrap()
}

fn words(n: usize, offset: usize) -> Vec<F> {
    (0..n)
        .map(|i| F::new(u64::MAX - (i * i + 7 * offset) as u64))
        .collect()
}

#[test]
fn public_tables_and_transcript() {
    for (n, lwe, width) in [
        (256, 192, 4),
        (512, 384, 8),
        (1024, 728, 8),
        (1024, 728, 16),
    ] {
        let cfg = Config::new::<F>(n, lwe, 5, 1).unwrap();
        let acc = words(2 * n, 6);
        let a = words(lwe, 4);
        let b = F::new(173);
        let vars = (2 * n / width).ilog2() as usize;
        let input = input_dimensions(vars, width, &cfg, &acc).unwrap();
        let want: Vec<F> = acc[..n].iter().chain(&acc[..n]).map(|&x| -x).collect();
        let table = PackedTable::new(vars, width, want).unwrap();
        assert_eq!(encoded(&input), encoded(&table));
        let mut mask = vec![F::new(0); 2 * n];
        let mut target = mask.clone();
        mask[0] = F::new(1);
        target[0] = a[0];
        for i in 1..lwe {
            mask[n - i] = F::new(1);
            target[n - i] = -a[i];
        }
        mask[n] = F::new(1);
        target[n] = b - acc[n] - packed_monomial::nand_lut::<F>(n, 1).unwrap()[0];
        let (x, y) = extraction_tables_dimensions(vars, width, &cfg, &acc, &a, b).unwrap();
        assert_eq!(encoded(&x.values()), encoded(&mask));
        assert_eq!(encoded(&y.values()), encoded(&target));
        let transcript = |src: &PackedTable<F>| {
            let mut t = Transcript::<F>::new_classical_atomic_columns(&[5; 64]);
            t.append_message(
                b"canonical key-switch virtual known input v16",
                &src.values().to_vec(),
            );
            let point = crate::virtual_queries::point(
                &mut t,
                vars,
                width,
                b"canonical key-switch virtual input challenges v16",
            )
            .unwrap();
            (point, t.get_challenge(b"next"))
        };
        let (query, next) = transcript(&input);
        let (old_query, old_next) = transcript(&table);
        assert_eq!(encoded(&query), encoded(&old_query));
        assert_eq!(encoded(&next), encoded(&old_next));
        for src in [&input, &x, &y] {
            assert_eq!(
                evaluate(src, &query).unwrap(),
                src.evaluate(&query).unwrap()
            );
            assert!(evaluate(src, &query[1..]).is_err());
        }
        let value = words(width, 11);
        let result = factors(&cfg, width, vars, &acc, &a, b, &query, &value).unwrap();
        assert_eq!(
            result,
            vec![
                value,
                x.evaluate(&query).unwrap(),
                y.evaluate(&query).unwrap()
            ]
        );
    }
}

#[test]
fn digit_order_and_width() {
    for width in [1, 4, 8, 16] {
        for bits in [1, 3, 5, 8, 16] {
            let rows: Vec<_> = (0..13).map(|i| words(width, i)).collect();
            let mut want = vec![F::new(0); width];
            let mut power = F::new(1);
            let base = usize_to_field_ks::<F>(1usize << bits);
            for row in &rows {
                for lane in 0..width {
                    want[lane] += power * row[lane];
                }
                power *= base;
            }
            let got = reconstruction(width, bits, &rows);
            assert!(equal(&want, &got));
            assert!(!equal(&want[1..], &got));
            want[width - 1] += F::new(1);
            assert!(!equal(&want, &got));
        }
    }
}
