fn power(mut x: F, mut i: usize) -> F {
    let mut a = F::one();
    while i > 0 {
        if i & 1 != 0 {
            a *= x;
        }
        x *= x;
        i >>= 1;
    }
    a
}

// WHIR emits bit-reversed evaluations. Window indices are orbit exponents.
fn orbit(coeff: &[F], n: usize, root: F) -> Vec<F> {
    let raw = fft_bit_reversed_ntt(coeff, n, root);
    let shift = usize::BITS - n.ilog2();
    (0..n)
        .into_par_iter()
        .map(|i| raw[i.reverse_bits() >> shift])
        .collect()
}

enum Variant {
    Rs,
    Projected { width: usize },
    Augmented { step: usize },
}

struct Plan {
    k: usize,
    n: usize,
    root: F,
    kind: Variant,
    weights: Vec<F>,
}

impl Plan {
    fn new(k: usize, blowup: usize, kind: Variant, rng: &mut StdRng) -> Self {
        Self::with_weights(k, blowup, kind, &mut || F::random(rng))
    }

    fn with_weights(k: usize, blowup: usize, kind: Variant, next: &mut impl FnMut() -> F) -> Self {
        assert!(k.is_power_of_two() && k >= 32);
        let params =
            Parameters::<F, GoldilocksExtension6>::new(k.ilog2() as usize, blowup, 1).unwrap();
        let n = k * blowup;
        let count = match kind {
            Variant::Rs => 0,
            Variant::Projected { width: w } => {
                assert!((1..k).contains(&w));
                n * (w - 1)
            }
            Variant::Augmented { step: d } => {
                assert!((2..k).contains(&d) && k * d + n < n * d);
                (n - 1) / d * 2 * d
            }
        };
        Self {
            k,
            n,
            root: params.domain_root,
            kind,
            weights: std::iter::repeat_with(next).take(count).collect(),
        }
    }

    // Fixed leading coefficient one for PRS. Every ARS coefficient is random.
    fn window(&self, row: usize) -> (usize, &[F], bool) {
        let (start, len, unit) = match self.kind {
            Variant::Rs => (row, 0, true),
            Variant::Projected { width: w } => (row, w - 1, true),
            Variant::Augmented { step: d } => (row * d, 2 * d, false),
        };
        (start, &self.weights[row * len..(row + 1) * len], unit)
    }

    fn apply(&self, row: usize, eval: impl Fn(usize) -> F) -> F {
        let (start, weights, unit) = self.window(row);
        let mut value = if unit { eval(start) } else { F::zero() };
        for (j, &weight) in weights.iter().enumerate() {
            value += weight * eval((start + usize::from(unit) + j) & (self.n - 1));
        }
        value
    }

    // Largest power-of-two spacing b with (h-1)b < k+h.
    fn reserved(&self, d: usize) -> (usize, usize) {
        let h = (self.n - 1) / d;
        let mut b = 1;
        while b < self.n && (h - 1) * 2 * b < self.k + h {
            b *= 2;
        }
        (h, b)
    }

    fn encode(&self, m: &[F]) -> Vec<F> {
        assert_eq!(m.len(), self.k);
        let n = self.n;
        match self.kind {
            Variant::Rs => orbit(m, n, self.root),
            Variant::Projected { .. } => {
                let e = orbit(m, n, self.root);
                (0..n)
                    .into_par_iter()
                    .map(|i| self.apply(i, |j| e[j]))
                    .collect()
            }
            Variant::Augmented { step: d } => {
                let (h, b) = self.reserved(d);
                let mut coeff = vec![F::zero(); self.k + h];
                let slots = (0..coeff.len()).filter(|&i| !(i % b == 0 && i / b < h));
                for (&x, i) in m.iter().zip(slots) {
                    coeff[i] = x;
                }
                let mut e = orbit(&coeff, n, self.root);
                let checks: Vec<_> = (0..h)
                    .into_par_iter()
                    .map(|j| self.apply(j, |i| e[i]))
                    .collect();
                let short = orbit(&checks, n / b, power(self.root, b));
                e.par_iter_mut()
                    .enumerate()
                    .for_each(|(i, x)| *x += short[i % (n / b)]);
                e
            }
        }
    }

    // MLE of generator row j for PRS/RS in the monomial basis. Least
    // significant bit first. This costs O(width log k), independent of n.
    fn generator_mle(&self, j: usize, point: &[F]) -> F {
        assert!(j < self.n && !matches!(self.kind, Variant::Augmented { .. }));
        assert_eq!(point.len(), self.k.ilog2() as usize);
        self.apply(j, |i| {
            let mut x = power(self.root, i);
            let mut product = F::one();
            for &z in point {
                product *= F::one() + z * (x - F::one());
                x *= x;
            }
            product
        })
    }
}
