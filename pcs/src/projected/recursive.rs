type E = GoldilocksExtension6;

struct Stage {
    plan: Plan,
    rows: usize,
    samples: usize,
    draws: usize,
}

struct Setup {
    stages: Vec<Stage>,
    tag: Digest512,
}

impl Setup {
    fn new(lift: bool) -> Self {
        let mut rng = StdRng::seed_from_u64(470);
        Self::build(lift, &mut || F::random(&mut rng))
    }

    fn build(lift: bool, next: &mut impl FnMut() -> F) -> Self {
        let geometry = setup::geometry(lift);
        let mut h = H::new();
        h.update_hash_value(b"hayate/prs/setup/v1");
        let mut stages = Vec::new();
        for &(k, rows, b, width, samples, draws) in geometry {
            let plan = Plan::with_weights(k, b, Variant::Projected { width }, next);
            for count in [k, rows, b, width, samples, draws] {
                h.update_hash_value(&(count as u64).to_le_bytes());
            }
            h.update_hash_value(&plan.root.value().to_le_bytes());
            for chunk in plan.weights.chunks(2048) {
                let mut buf = Vec::with_capacity(chunk.len() * 8);
                pack(chunk, &mut buf);
                h.update_hash_value(&buf);
            }
            stages.push(Stage {
                plan,
                rows,
                samples,
                draws,
            });
        }
        for pair in stages.windows(2) {
            assert_eq!(pair[0].plan.k, pair[1].plan.k * pair[1].rows);
        }
        Self {
            stages,
            tag: h.output_reset(),
        }
    }
}

fn pack(xs: &[F], bytes: &mut Vec<u8>) {
    for &x in xs {
        bytes.extend_from_slice(&x.value().to_le_bytes());
    }
}

// Challenge requests also advance the chain. Rejection sampling keeps
// individual limbs uniform in the ideal XOF model.
struct Tape(Digest512);
impl Tape {
    fn bind(&mut self, label: u8, bytes: &[u8]) {
        let mut h = H::new();
        h.update_hash_value(b"hayate/prs/chain/v1");
        h.update_hash_value(self.0.as_ref());
        h.update_hash_value(&[label]);
        h.update_hash_value(&(bytes.len() as u64).to_le_bytes());
        h.update_hash_value(bytes);
        self.0 = h.output_reset();
    }
    fn fields(&mut self, label: u8, values: &[E]) {
        let mut buf = Vec::with_capacity(values.len() * 48);
        for x in values {
            pack(x.as_base_slice(), &mut buf);
        }
        self.bind(label, &buf)
    }
    fn start(setup: &Setup, root: &Digest512, weights: &Prepared<'_>, targets: &[E]) -> Self {
        let mut tape = Tape(setup.tag);
        tape.bind(0, root.as_ref());
        weights.absorb(&mut tape);
        tape.fields(2, targets);
        tape
    }
    fn words(&mut self, label: u8, count: usize) -> impl Iterator<Item = u64> + use<> {
        self.bind(label, &(count as u64).to_le_bytes());
        let mut xof = Shake256::default();
        xof.update(b"hayate/prs/draw/v1");
        xof.update(self.0.as_ref());
        let mut reader = xof.finalize_xof();
        #[cfg(feature = "hash-audit")]
        let name = self.0;
        std::iter::repeat_with(move || {
            let mut buf = [0; 8];
            reader.read(&mut buf);
            #[cfg(feature = "hash-audit")]
            receipt::word(name, buf);
            u64::from_le_bytes(buf)
        })
    }
    fn draw(&mut self, label: u8, count: usize) -> Vec<E> {
        let mut stream = self.words(label, count).filter(|&x| x < F::MODULUS_VALUE);
        (0..count)
            .map(|_| E::from_base_fn(|_| F::new(stream.next().unwrap())))
            .collect()
    }
    fn points(&mut self, s: &Stage) -> Vec<Vec<E>> {
        let m = s.plan.k.ilog2() as usize;
        self.draw(3, m * s.samples)
            .chunks_exact(m)
            .map(<[_]>::to_vec)
            .collect()
    }
    fn indices(&mut self, s: &Stage) -> Vec<usize> {
        let mut ids = self
            .words(4, s.draws)
            .take(s.draws)
            .map(|x| x as usize & (s.plan.n - 1))
            .collect::<Vec<_>>();
        ids.sort_unstable();
        ids.dedup();
        ids
    }
}

fn leaf_hash(i: usize, column: &[F]) -> Digest512 {
    let mut bytes = Vec::with_capacity(24 + column.len() * 8);
    bytes.extend_from_slice(b"PRS-col1");
    bytes.extend_from_slice(&(i as u64).to_le_bytes());
    bytes.extend_from_slice(&(column.len() as u64).to_le_bytes());
    pack(column, &mut bytes);
    let mut h = H::new();
    h.update_hash_value(&bytes);
    h.output_reset()
}

#[derive(Serialize, Deserialize, Clone)]
struct Opening {
    symbols: Vec<F>,
    path: MerkleMultiProof<Digest512>,
}

struct Oracle {
    tree: MerkleTree<H>,
    lanes: Vec<Vec<F>>,
}

impl Oracle {
    fn commit(lanes: Vec<Vec<F>>) -> Self {
        let n = lanes[0].len();
        // Use the same eight-way SHAKE backend as the WHIR tree. The
        // verifier independently reconstructs each leaf preimage.
        assert_eq!(n % 8, 0);
        let mut leaves = vec![Digest512::default(); n];
        leaves.par_chunks_exact_mut(8).enumerate().for_each_init(
            || std::array::from_fn::<_, 8, _>(|_| Vec::with_capacity(24 + 8 * lanes.len())),
            |buffers, (group, out)| {
                for (j, buf) in buffers.iter_mut().enumerate() {
                    let i = group * 8 + j;
                    buf.clear();
                    buf.extend_from_slice(b"PRS-col1");
                    buf.extend_from_slice(&(i as u64).to_le_bytes());
                    buf.extend_from_slice(&(lanes.len() as u64).to_le_bytes());
                    for lane in &lanes {
                        buf.extend_from_slice(&lane[i].value().to_le_bytes());
                    }
                }
                out.copy_from_slice(&H::hash_8x(buffers.each_ref().map(Vec::as_slice)));
            },
        );
        let mut tree = MerkleTree::<H>::new();
        tree.generate(&leaves);
        Self { tree, lanes }
    }
    fn base(s: &Stage, m: &[F]) -> Self {
        assert_eq!(m.len(), s.rows * s.plan.k);
        Self::commit(
            m.chunks_exact(s.plan.k)
                .map(|row| s.plan.encode(row))
                .collect(),
        )
    }
    fn extension(s: &Stage, m: &[E]) -> Self {
        assert_eq!(m.len(), s.rows * s.plan.k);
        Self::commit(
            m.chunks_exact(s.plan.k)
                .flat_map(|row| {
                    (0..E::D).map(move |d| {
                        s.plan
                            .encode(&row.iter().map(|x| x.as_base_slice()[d]).collect::<Vec<_>>())
                    })
                })
                .collect(),
        )
    }
    fn open(&self, ids: &[usize]) -> Opening {
        Opening {
            symbols: ids
                .iter()
                .flat_map(|&i| self.lanes.iter().map(move |r| r[i]))
                .collect(),
            path: self.tree.query_multi(ids),
        }
    }
}

impl Opening {
    fn values(&self, ids: &[usize], fold: &[E], base: bool) -> Option<Vec<E>> {
        let width = fold.len() * if base { 1 } else { E::D };
        if self.symbols.len() != width * ids.len() {
            return None;
        }
        Some(
            self.symbols
                .chunks_exact(width)
                .map(|c| {
                    if base {
                        E::dot_base(fold, c)
                    } else {
                        fold.iter()
                            .zip(c.chunks_exact(E::D))
                            .fold(E::zero(), |a, (&w, x)| a + w * E::from_base_slice(x))
                    }
                })
                .collect(),
        )
    }
    fn authenticate(&self, s: &Stage, root: &Digest512, ids: &[usize], base: bool) -> bool {
        let width = s.rows * if base { 1 } else { E::D };
        sparse::authenticate(self, root, s.plan.n.ilog2() as usize, ids, width)
    }
}

#[derive(Clone, Serialize, Deserialize)]
struct Round {
    // Row values for each sample in point-major order.
    answers: Vec<E>,
    // The value at zero and quadratic coefficient of each sumcheck.
    polys: Vec<[E; 2]>,
    opening: Opening,
}
