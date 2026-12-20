//! Canonical Protocol 13 row production from coefficient-domain evaluation keys.
//! Use a local registered verifier or supply a trusted online program.

#[cfg(test)]
use super::Domain;
use super::Program;
use super::fold::{self, Weights};
use super::kernel::{self, StagePlan, row_access};
use super::native::{Packet, Pair, Query, Registered, SessionRoots, Tables};
use crate::utils::hash::Digest512;
use crate::whir::{evals_to_monomial_coeffs_serial, fft_bit_reversed_ntt_serial_from_coeffs};
use algebra::{Field, Goldilocks as F, NTTField, transformation::AbstractNTT};
use rayon::prelude::*;
use sha3::Shake256;
#[cfg(test)]
use sha3::digest::{ExtendableOutput, Update, XofReader};

mod base;
mod metered;
mod registered;
mod session;
pub use base::{BaseTree, ExtensionTree, Installed, MaskTree, Prepared, Recorded};
pub use metered::{BatchSession, BatchState, MeasuredSession, ProgramInput, RunStatus};
pub use registered::{ProvingInput, RegisteredTrace};
pub use session::{InstalledService, PreparedVerifiers};

const N: usize = 1024;
#[cfg(test)]
const D: usize = 728;
#[cfg(test)]
const ROW: usize = 1 << 18;
#[cfg(test)]
const MODULUS: u64 = 18446744069414584321;

type Cipher = [Vec<F>; 2];
type Transform = <F as NTTField>::Table;

struct Private<'a, R>(&'a mut R);

impl<R: rand::CryptoRng> fold::PrivateWords for Private<'_, R> {
    fn word(&mut self) -> u64 {
        self.0.next_u64()
    }
}

/// Sample private stream zero once per job. Retain it for that job's other
/// auxiliary computations. Discard the job if a word exhausts its attempts.
pub fn sample_auxiliary<R: rand::CryptoRng>(rng: &mut R) -> Option<Box<fold::Auxiliary>> {
    sample_private(rng)
}

pub(super) fn sample_private<R: rand::CryptoRng, const N: usize>(
    rng: &mut R,
) -> Option<Box<[u64; N]>> {
    let mut memory: Box<[u64; N]> = vec![0; N].into_boxed_slice().try_into().ok()?;
    if fold::fill_private(&mut Private(rng), &mut *memory) {
        Some(memory)
    } else {
        None
    }
}

fn zero() -> F {
    F::new(0)
}

#[cfg(test)]
fn empty() -> Cipher {
    std::array::from_fn(|_| vec![zero(); N])
}

/// Input key shape or native transform mismatch.
#[derive(Debug, PartialEq, Eq)]
pub enum KeyError {
    /// Expected 728 controls of sixteen rows and thirteen switching rows.
    Dimensions,
    /// The native 1024-point negacyclic transform is unavailable or incompatible.
    Transform,
}

/// Trusted key in the native transform basis.
pub struct PublicKey {
    blind: Vec<Cipher>,
    switch: Vec<Cipher>,
    table: std::sync::Arc<Transform>,
}

impl kernel::key_setup::Permutation for Transform {
    #[inline]
    fn reverse10(index: usize) -> usize {
        index.reverse_bits() >> (usize::BITS - 10)
    }
}

impl kernel::key_setup::Owner<F> for std::sync::Arc<Transform> {
    type Table = Transform;

    fn obtain() -> Option<Self> {
        F::get_ntt_table(10).ok()
    }

    fn table(&self) -> &Transform {
        self
    }

    fn transform_rows(&self, blind: &mut [Cipher], switch: &mut [Cipher]) {
        blind
            .par_iter_mut()
            .chain(switch.par_iter_mut())
            .for_each(|row| kernel::key_setup::prepare(&**self, row));
    }
}

#[cfg(test)]
fn transform() -> Result<std::sync::Arc<Transform>, KeyError> {
    kernel::key_setup::checked::<F, _>().ok_or(KeyError::Transform)
}

impl PublicKey {
    /// Each row is a pair of coefficient polynomials, mask then body.
    /// Blind rows are ordered by control, source half and ascending byte level.
    /// Switching rows use ascending five-bit levels.
    pub fn new(
        mut blind: Vec<[Vec<F>; 2]>,
        mut switch: Vec<[Vec<F>; 2]>,
    ) -> Result<Self, KeyError> {
        use kernel::key_setup::Admission;

        let table = match kernel::key_setup::install(&mut blind, &mut switch) {
            Admission::Dimensions => return Err(KeyError::Dimensions),
            Admission::Transform => return Err(KeyError::Transform),
            Admission::Ready(table) => table,
        };
        Ok(Self {
            blind,
            switch,
            table,
        })
    }

    /// Recompute the canonical public PBS output. The two polynomials
    /// of each key row remain in memory across registrations.
    pub fn evaluate(&self, pair: &Pair) -> [u64; 729] {
        self.trace::<false>(pair).output()
    }

    /// Return the claimed result and the two pre-bias accumulator
    /// polynomials for the registered transcript in one evaluation.
    pub fn evaluate_with_accumulator(&self, pair: &Pair) -> ([u64; 729], [u64; 2048]) {
        let (trace, acc) = self.trace_and_accumulator::<false>(pair);
        (trace.output(), kernel::pbs::accumulator_words(&acc))
    }

    /// Share the saved rounds, final accumulator and input pair across
    /// the two four-lane stages and the registered public transcript.
    pub fn stage_trace<'a>(&'a self, pair: &'a Pair) -> StageTrace<'a> {
        let (trace, accumulator) = self.trace_and_accumulator::<true>(pair);
        StageTrace {
            key: self,
            pair,
            trace,
            accumulator,
        }
    }

    fn blind_word(&self, row: usize, column: usize) -> F {
        kernel::row_access::blind(&self.blind, row, column)
    }

    fn trace<const SAVE: bool>(&self, pair: &Pair) -> Trace {
        self.trace_and_accumulator::<SAVE>(pair).0
    }

    fn trace_and_accumulator<const SAVE: bool>(&self, pair: &Pair) -> (Trace, Cipher) {
        kernel::pbs::evaluate(&*self.table, &self.blind, &self.switch, pair.words(), SAVE)
    }
}

impl kernel::accumulator::Word for F {
    #[inline]
    fn from_word(x: u64) -> Self {
        F::new(x)
    }
    #[inline]
    fn to_word(self) -> u64 {
        self.value()
    }
    #[inline]
    fn plus(self, rhs: Self) -> Self {
        self + rhs
    }
    #[inline]
    fn minus(self, rhs: Self) -> Self {
        self - rhs
    }
    #[inline]
    fn negated(self) -> Self {
        -self
    }
}

impl kernel::pbs::Plan<F> for Transform {
    #[inline]
    fn zero_row(&self) -> Vec<F> {
        vec![zero(); N]
    }
}

impl kernel::product::Word for F {
    #[inline]
    fn canonical(&self) -> u64 {
        self.value()
    }

    #[inline]
    fn small(value: u64) -> Self {
        F::new(value)
    }

    #[inline]
    fn plus_product(&self, a: &Self, b: &Self) -> Self {
        *self + *a * *b
    }
}

impl kernel::product::Plan<F> for Transform {
    #[inline]
    fn forward(&self, x: &mut [F]) {
        self.transform_slice(x);
    }

    #[inline]
    fn inverse(&self, x: &mut [F]) {
        self.inverse_transform_slice(x);
    }
}

#[cfg(test)]
fn multiply(
    table: &Transform,
    key: &[Cipher],
    source: &[Vec<F>],
    bits: usize,
    levels: usize,
    digit: &mut [F],
) -> Cipher {
    kernel::product::multiply(table, key, source, bits, levels, empty(), digit)
}

#[cfg(test)]
type Step = kernel::pbs::Step<F>;
type Trace = kernel::pbs::Trace<F>;

/// Saved rotation and switching state for one input pair.
pub struct StageTrace<'a> {
    key: &'a PublicKey,
    pair: &'a Pair,
    trace: Trace,
    accumulator: Cipher,
}

impl fold::StageRead for StageTrace<'_> {
    fn witness(&self, row: usize, column: usize) -> u64 {
        self.trace.witness(row, column).value()
    }

    fn blind(&self, row: usize, column: usize) -> u64 {
        self.key.blind_word(row, column).value()
    }

    fn coefficient(&self, row: usize, column: usize) -> u64 {
        self.trace.coefficients(row, column).value()
    }

    fn borrow(&self, row: usize, column: usize) -> u64 {
        self.trace.borrows(row, column).value()
    }
}

impl kernel::LookupTrace for StageTrace<'_> {
    fn delta(&self, round: usize, half: usize, column: usize) -> u64 {
        kernel::LookupTrace::delta(&self.trace, round, half, column)
    }

    fn mask(&self, column: usize) -> u64 {
        kernel::LookupTrace::mask(&self.trace, column)
    }
}

impl StageTrace<'_> {
    /// Count both logical copies of each comparison and aggregate zero padding.
    pub fn multiplicities(
        &self,
        coins: &super::veil::ProofCoins,
    ) -> Option<(Box<fold::Auxiliary>, Box<fold::Auxiliary>)> {
        let mut rotation = coins.rotation_multiplicity().finish();
        if !kernel::lookup_histogram(&self.trace, true, &mut rotation) {
            return None;
        }
        let mut switching = coins.switching_multiplicity().finish();
        if !kernel::lookup_histogram(&self.trace, false, &mut switching) {
            return None;
        }
        Some((rotation, switching))
    }

    /// Start a fresh job and retain its sampled auxiliary words alongside both plans.
    pub fn sample_stages<R: rand::CryptoRng>(
        &self,
        rng: &mut R,
    ) -> Option<(Box<fold::Auxiliary>, StagePlan, StagePlan)> {
        let memory = sample_auxiliary(rng)?;
        let (left, right) = self.registered_stages(&memory);
        Some((memory, left, right))
    }

    /// Compute the two fixed v13 projections using this job's auxiliary memory.
    /// For other GKR chains use stages_with_queries instead.
    pub fn registered_stages(&self, memory: &fold::Auxiliary) -> (StagePlan, StagePlan) {
        let rotation = kernel::masked_rotation_stage(
            fold::rotation_projection(self),
            &fold::rotation_pads(memory),
        );
        let switching = kernel::masked_switching_stage(
            fold::switching_projection(self),
            &fold::switching_pads(memory),
        );
        (rotation, switching)
    }

    /// Use stream zero of this job for both registered stages.
    pub fn stages_with_queries(
        &self,
        rotation: &[Weights],
        switching: &[Weights],
        memory: &fold::Auxiliary,
    ) -> Option<(StagePlan, StagePlan)> {
        if rotation.len() != 16 || switching.len() != 9 {
            return None;
        }
        let left = self.rotation_stage(rotation, &fold::rotation_pads(memory))?;
        let right = self.switching_stage(switching, &fold::switching_pads(memory))?;
        Some((left, right))
    }

    /// Fold the 186 physical rotation rows one at a time at depth 16.
    pub fn rotation_stage(&self, query: &[Weights], pads: &[u64; 744]) -> Option<StagePlan> {
        Some(kernel::masked_rotation_stage(
            fold::rotation_bank(self, query)?,
            pads,
        ))
    }

    /// Fold the 13 coefficient and 12 borrow rows at depth 9.
    pub fn switching_stage(&self, query: &[Weights], pads: &[u64; 100]) -> Option<StagePlan> {
        Some(kernel::masked_switching_stage(
            fold::switching_bank(self, query)?,
            pads,
        ))
    }
}

impl Trace {
    fn witness(&self, row: usize, pos: usize) -> F {
        kernel::row_access::witness(self, row, pos)
    }

    #[cfg(test)]
    fn flags(&self, row: usize, pos: usize) -> F {
        kernel::row_access::flags(self, row, pos)
    }

    fn coefficients(&self, row: usize, k: usize) -> F {
        F::new(kernel::coefficient(self, row, k))
    }

    fn borrows(&self, row: usize, k: usize) -> F {
        F::new(kernel::borrow_cell(self, row, k) as u64)
    }
}

fn encode(mut row: Vec<F>, depth: u32, width: usize) -> Vec<F> {
    encode_in_place(&mut row, depth, width)
}

fn encode_in_place(row: &mut [F], depth: u32, width: usize) -> Vec<F> {
    evals_to_monomial_coeffs_serial(row);
    let size = (1usize << depth) * width;
    let mut root = F::new(1753635133440165772);
    for _ in size.ilog2()..32 {
        root = root * root;
    }
    fft_bit_reversed_ntt_serial_from_coeffs(row, size, root)
}

#[cfg(test)]
fn digest(hash: Shake256, bytes: &[u8]) -> Digest512 {
    Digest512(kernel::xof::digest(hash, bytes))
}

#[cfg(test)]
fn tree(domain: &Shake256, ctx: Digest512, source: impl row_access::Rows<F> + Sync) -> Digest512 {
    Digest512(kernel::tree_fold::root(&Workers, domain, &ctx.0, &source))
}

struct Workers;

impl<R: row_access::Rows<F> + Sync> kernel::tree_fold::Parallel<Shake256, R, F> for Workers {
    fn encode(&self, source: &R, shape: &row_access::Layout) -> Vec<Vec<F>> {
        (0..shape.rows)
            .into_par_iter()
            .map_init(
                || vec![zero(); shape.cells],
                |raw, i| {
                    row_access::gather(source, i, raw);
                    encode_in_place(raw, shape.depth, shape.width)
                },
            )
            .collect()
    }

    fn leaves(
        &self,
        prefix: &Shake256,
        shape: &row_access::Layout,
        symbols: Vec<Vec<F>>,
    ) -> Vec<[u8; 64]> {
        (0..shape.leaves)
            .into_par_iter()
            .map_init(
                || kernel::merkle::scratch(shape.rows, shape.width),
                |buf, i| kernel::merkle::leaf(prefix, &symbols, shape.width, i, buf),
            )
            .collect()
    }

    fn parents(&self, domain: &Shake256, level: u8, layer: Vec<[u8; 64]>) -> Vec<[u8; 64]> {
        kernel::retained_tree::Parents::parents(self, domain, level, &layer)
    }
}

impl kernel::retained_tree::Parents<Shake256> for Workers {
    fn parents(&self, domain: &Shake256, level: u8, layer: &Vec<[u8; 64]>) -> Vec<[u8; 64]> {
        layer
            .par_chunks_exact(2)
            .enumerate()
            .map(|(i, children)| {
                kernel::merkle::join(domain, level, i as u32, &children[0], &children[1])
            })
            .collect()
    }
}

impl kernel::merkle::Word for F {
    #[inline]
    fn canonical(&self) -> u64 {
        self.value()
    }
}

/// Remaining boundary between typed online proof data and the command loop.
/// The constructor is trusted verifier code, never supplied by the client.
pub trait Verifier<Q> {
    /// The deterministic command machine for this type of proof.
    type State: Program<Query, Vec<u8>>;
    /// Bind one request to the trusted key, pair and registered packet.
    fn start(&self, key: &PublicKey, inputs: &Pair, packet: &Packet, proof: &Q) -> Self::State;
}

/// Concrete key and registration tree producer with an online verifier.
pub struct Native<V> {
    key: PublicKey,
    verifier: V,
}

impl kernel::tree_fold::Wrapped for Digest512 {
    fn wrap(digest: [u8; 64]) -> Self {
        Self(digest)
    }
}

impl PublicKey {
    /// Compute both reusable commitments once, on the independent key domain.
    pub fn register<V>(self, verifier: V) -> Registered<Native<V>> {
        let bound = kernel::tree_fold::initialize(&Workers, &self.blind, &self.switch)
            .expect("fixed v13 key schedule");
        Registered::from_bound(
            Native {
                key: self,
                verifier,
            },
            bound,
        )
    }
}

impl<V> Native<V> {
    fn session_roots(&self, setup: &Shake256, inputs: &Pair) -> SessionRoots {
        let trace = self.key.trace::<true>(inputs);
        kernel::tree_fold::session(&Workers, setup, &trace)
    }
}

impl<V: Verifier<Q>, Q> Tables<Q> for Native<V> {
    type Verifier = V::State;

    fn roots(&self, setup: &Shake256, inputs: &Pair) -> SessionRoots {
        self.session_roots(setup, inputs)
    }

    fn program(&self, inputs: &Pair, packet: &Packet, payload: &Q) -> V::State {
        self.verifier.start(&self.key, inputs, packet, payload)
    }
}

#[cfg(test)]
mod tests {
    use super::kernel::Tree;
    use super::*;

    #[test]
    fn coefficient_key_shape_is_exact() {
        let row = || std::array::from_fn(|_| vec![(); N]);
        let mut blind = vec![row(); 16 * D];
        let mut switch = vec![row(); 13];
        let fits = kernel::key_setup::dimensions;
        assert!(fits(&blind, &switch));
        assert!(!fits(&blind[1..], &switch));
        assert!(!fits(&blind, &switch[1..]));
        for half in 0..2 {
            for i in [0, 16 * D - 1] {
                blind[i][half].pop().unwrap();
                assert!(!fits(&blind, &switch));
                blind[i][half].push(());
            }
            for i in [0, 12] {
                switch[i][half].push(());
                assert!(!fits(&blind, &switch));
                switch[i][half].pop().unwrap();
            }
        }
        assert!(fits(&blind, &switch));
    }

    #[test]
    fn key_worker_normalizes_in_place() {
        let table = transform().unwrap();
        let mut row = empty();
        for (side, poly) in row.iter_mut().enumerate() {
            for (i, x) in poly.iter_mut().enumerate() {
                *x = F::new(match (i + side) % 5 {
                    0 => MODULUS,
                    1 => u64::MAX,
                    2 => MODULUS - 1,
                    3 => MODULUS + i as u64,
                    _ => i as u64,
                });
            }
        }
        let before = row.each_ref().map(|p| p.as_ptr());
        let expected = row.each_ref().map(|p| {
            let mut canonical = p.iter().map(|x| x.canonicalized()).collect::<Vec<_>>();
            table.transform_slice(&mut canonical);
            canonical
        });
        kernel::key_setup::prepare(&*table, &mut row);
        assert_eq!(before, row.each_ref().map(|p| p.as_ptr()));
        assert_eq!(row, expected);
    }

    #[test]
    fn every_registration_leaf_replaces_its_scratch() {
        let domain = Domain::Setup(17, [0x59; 32]).shake();
        let context = [0xc7; 64];
        for kind in [
            Tree::Blind,
            Tree::Switch,
            Tree::Witness,
            Tree::Flags,
            Tree::Coefficients,
            Tree::Borrows,
        ] {
            let (_, rows, width, tag) = kernel::geometry(&kind);
            let prefix = kernel::merkle::seed(&domain, &tag, &context);
            let symbols: Vec<Vec<F>> = (0..rows)
                .map(|r| {
                    (0..3 * width)
                        .map(|k| F::new(MODULUS - 1 - (r * 100 + k) as u64))
                        .collect()
                })
                .collect();
            let mut scratch = kernel::merkle::scratch(rows, width);
            assert_eq!(scratch.len(), 16 + 8 * width * rows);
            scratch.fill(0xdd);
            for i in [2, 0, 1, 0] {
                let mut independent = (i as u64).to_le_bytes().to_vec();
                independent.extend_from_slice(&((width * rows) as u64).to_le_bytes());
                for row in &symbols {
                    for x in &row[i * width..(i + 1) * width] {
                        independent.extend_from_slice(&x.value().to_le_bytes());
                    }
                }
                let mut state = domain.clone();
                state.update(&tag);
                state.update(&context);
                let actual = kernel::merkle::leaf(&prefix, &symbols, width, i, &mut scratch);
                assert_eq!(scratch, independent);
                assert_eq!(actual, digest(state, &independent).0);
            }
        }
    }

    #[test]
    fn registration_parent_framing() {
        let left = std::array::from_fn(|i| i as u8);
        let right = std::array::from_fn(|i| 255 - i as u8);
        let domain = Domain::Setup(731, [0xa5; 32]).shake();
        for (level, index) in [(1, 0), (19, 0), (1, 262143), (255, u32::MAX)] {
            let mut state = domain.clone();
            state.update(&[1, level]);
            state.update(&index.to_le_bytes());
            state.update(&left);
            assert_eq!(
                kernel::merkle::join(&domain, level, index, &left, &right),
                digest(state, &right).0,
            );
        }
    }

    #[test]
    fn canonical_public_arrays() {
        let mut acc = empty();
        for j in 0..N {
            acc[0][j] = F::new(MODULUS + j as u64);
            acc[1][j] = F::new(MODULUS - j as u64 - 1);
        }
        let packed = kernel::pbs::accumulator_words(&acc);
        for j in 0..N {
            assert_eq!(packed[j], j as u64);
            assert_eq!(packed[N + j], MODULUS - j as u64 - 1);
        }
        let trace = Trace {
            steps: Vec::new(),
            nonce: [vec![zero(); N]],
            increment: acc,
            body: F::new(3),
        };
        let out = trace.output();
        assert_eq!(out[0], 0);
        for i in 1..D {
            assert_eq!(out[i], MODULUS - (N - i) as u64);
        }
        assert_eq!(out[D], 2);
    }

    #[test]
    fn accumulator_rows_and_extraction() {
        use kernel::accumulator;
        let mut inputs = [0; 1458];
        for (i, word) in inputs.iter_mut().enumerate() {
            *word = ((i as u128 * 982_319_221_555_182_707) % MODULUS as u128) as u64;
        }
        for i in 0..=D {
            let sum = (inputs[i] as u128 + inputs[729 + i] as u128) % MODULUS as u128;
            let e = (2048 * sum + (MODULUS / 2) as u128) / MODULUS as u128;
            assert_eq!(accumulator::angle::<F>(&inputs, i), e as usize % 2048);
        }
        let scale = F::new(MODULUS / 8);
        let before: Vec<_> = inputs[..N].iter().map(|&w| F::new(w)).collect();
        let mut seeded = vec![zero(); N];
        let mut delta = vec![zero(); N];
        let mut rotated = vec![zero(); N];
        for shift in [0, 1, 255, 256, 767, 768, N - 1, N, N + 1, 2 * N - 1] {
            accumulator::seed(scale, &mut seeded, shift);
            accumulator::difference(&before, shift, &mut delta);
            accumulator::combine(&before, &delta, &mut rotated);
            // Check by sending each source forward through X^shift.
            for (j, &x) in before.iter().enumerate() {
                let dest = j + shift;
                let negative = dest / N % 2 == 1;
                let lut = if j < 768 { scale } else { -scale };
                assert_eq!(
                    seeded[dest % N].value(),
                    (if negative { -lut } else { lut }).value()
                );
                assert_eq!(
                    rotated[dest % N].value(),
                    (if negative { -x } else { x }).value()
                );
            }
        }
        let mut nonce = vec![scale; N];
        accumulator::nonce(&before, &mut nonce);
        for (x, y) in before.iter().zip(&nonce) {
            assert_eq!((*x + *y).value(), 0);
        }
        let product = [before, nonce];
        for i in 0..=D {
            let expected = match i {
                0 => product[0][0],
                D => scale + product[1][0],
                _ => -product[0][N - i],
            };
            assert_eq!(accumulator::output(scale, &product, i), expected.value());
        }
    }

    #[test]
    #[ignore = "full 728-control key and saved trace, run in release mode"]
    fn sparse_coefficient_reference() {
        // Each key polynomial below is zero or a single monomial. Evaluate
        // the negacyclic products in the coefficient domain, without NTTs.
        fn add_monomial(
            dst: &mut [F],
            src: &[F],
            bits: usize,
            level: usize,
            degree: usize,
            factor: u64,
        ) {
            for (i, x) in src.iter().enumerate() {
                let digit = (x.value() >> (bits * level)) & ((1 << bits) - 1);
                let term = F::new(digit) * F::new(factor);
                let k = i + degree;
                dst[k % N] += if k >= N { -term } else { term };
            }
        }
        fn shift(src: &[F], e: usize) -> Vec<F> {
            let mut dst = vec![zero(); N];
            for (i, &x) in src.iter().enumerate() {
                let k = (i + e) % (2 * N);
                dst[k % N] = if k >= N { -x } else { x };
            }
            dst
        }
        fn check(a: &Cipher, b: &Cipher) {
            for h in 0..2 {
                assert_eq!(a[h].len(), N);
                for (x, y) in a[h].iter().zip(&b[h]) {
                    assert_eq!(x.value(), y.value());
                }
            }
        }

        // Control, input half and byte, output half, degree, coefficient.
        let taps = [
            (0, 8, 0, 0, 73),
            (0, 15, 1, N - 1, MODULUS - 91),
            (1, 0, 1, 512, 101),
            (1, 7, 0, 19, 149),
            (31, 13, 0, 127, MODULUS / 4),
            (D - 1, 1, 1, 1, MODULUS - 31),
            (D - 1, 9, 0, 727, 1039),
        ];
        let switching = [
            (0, 0, 957, 123),
            (2, 0, 89, 71),
            (7, 1, 512, 5),
            (12, 1, 1, 23),
        ];
        let mut blind = vec![empty(); D * 16];
        let mut switch = vec![empty(); 13];
        for &(i, t, h, j, x) in &taps {
            blind[i * 16 + t][h][j] = F::new(x);
        }
        for &(t, h, j, x) in &switching {
            switch[t][h][j] = F::new(x);
        }
        let key = PublicKey::new(blind, switch).unwrap();
        let words = std::array::from_fn(|i| {
            (((i as u128 + 11) * 733_912_301_040_291_417) % MODULUS as u128) as u64
        });
        let angle = |i: usize| {
            let x = (words[i] as u128 + words[729 + i] as u128) % MODULUS as u128;
            ((2048 * x + (MODULUS / 2) as u128) / MODULUS as u128) as usize % 2048
        };
        let pair = Pair::new(words).unwrap();
        let (saved, actual) = key.trace_and_accumulator::<true>(&pair);
        let (plain, final_acc) = key.trace_and_accumulator::<false>(&pair);
        assert_eq!(saved.steps.len(), D);
        assert!(plain.steps.is_empty());
        let bias = F::new(MODULUS / 8);
        let lut = (0..N)
            .map(|j| if j < 768 { bias } else { -bias })
            .collect::<Vec<_>>();
        let mut acc = [vec![zero(); N], shift(&lut, 2048 - angle(D))];
        for (i, step) in saved.steps.iter().enumerate() {
            check(&step.before, &acc);
            let delta = std::array::from_fn(|h| {
                let mut d = shift(&acc[h], angle(i));
                for (x, y) in d.iter_mut().zip(&acc[h]) {
                    *x -= *y;
                }
                d
            });
            check(&step.delta, &delta);
            let mut product = empty();
            for &(control, t, h, degree, factor) in &taps {
                if control == i {
                    add_monomial(&mut product[h], &delta[t / 8], 8, t % 8, degree, factor);
                }
            }
            check(&step.product, &product);
            for h in 0..2 {
                for (x, y) in acc[h].iter_mut().zip(&product[h]) {
                    *x += *y;
                }
            }
        }
        check(&actual, &acc);
        check(&final_acc, &acc);
        let nonce = acc[0].iter().map(|&x| -x).collect::<Vec<_>>();
        let mut increment = empty();
        for &(t, h, degree, factor) in &switching {
            add_monomial(&mut increment[h], &nonce, 5, t, degree, factor);
        }
        let expected = std::array::from_fn(|i| match i {
            0 => increment[0][0].value(),
            D => (acc[1][0] + bias + increment[1][0]).value(),
            _ => (-increment[0][N - i]).value(),
        });
        assert!(expected[..D].iter().any(|&x| x != 0));
        for trace in [saved, plain] {
            check(&trace.increment, &increment);
            assert_eq!(trace.output(), expected);
        }
    }

    #[test]
    fn rotation_and_gadgets() {
        for e in 0..2 * N {
            assert_eq!((kernel::inverse_rotation(e) + e) % (2 * N), 0);
            for i in 0..N {
                let target = (i + e) % (2 * N);
                assert_eq!(kernel::rotation_source(target % N, e), (i, target >= N));
            }
        }
        for x in [0, 1, 31, 32, 255, 256, 0xabcdef1234567890, MODULUS - 1] {
            for (bits, levels) in [(5, 13), (8, 8)] {
                let mut rebuilt = 0u128;
                for level in (0..levels).rev() {
                    let digit = kernel::gadget_digit(x, bits, level);
                    assert!(digit < 1 << bits);
                    rebuilt = (rebuilt << bits) + u128::from(digit);
                }
                assert_eq!(rebuilt, u128::from(x));
            }
        }
    }

    #[test]
    fn native_product() {
        let table = transform().unwrap();
        let mut key = vec![empty(); 13];
        key[0][0][1] = F::new(1);
        key[1][1][0] = F::new(2);
        for row in &mut key {
            for poly in row {
                table.transform_slice(poly);
            }
        }
        let mut source = vec![zero(); N];
        source[N - 1] = F::new(35);
        let product = multiply(&table, &key, &[source], 5, 13, &mut vec![zero(); N]);
        assert_eq!(product[0][0].value(), MODULUS - 3);
        assert_eq!(product[1][N - 1].value(), 2);
        assert!(product[0][1..].iter().all(|v| v.value() == 0));
    }

    #[test]
    fn both_product_layouts_overwrite_scratch() {
        use rand::{RngCore, SeedableRng, rngs::StdRng};
        let mut rng = StdRng::from_seed([31; 32]);
        let table = transform().unwrap();
        let mut scratch = vec![F::new(u64::MAX); N];
        for (bits, levels, halves) in [(8, 8, 2), (5, 13, 1), (8, 8, 2)] {
            let mut key = vec![empty(); halves * levels];
            for p in key.iter_mut().flatten() {
                p.iter_mut()
                    .for_each(|x| *x = F::new(rng.next_u64()).canonicalized());
                table.transform_slice(p);
            }
            let mut source = vec![vec![zero(); N]; halves];
            for p in &mut source {
                p.iter_mut().for_each(|x| *x = F::new(rng.next_u64()));
                p[0] = F::new(MODULUS);
                p[1] = F::new(u64::MAX);
                p[N - 1] = F::new(MODULUS - 1);
            }

            let product = multiply(&table, &key, &source, bits, levels, &mut scratch);
            let mut expected = empty();
            for (h, p) in source.iter().enumerate() {
                for j in 0..levels {
                    let mut d: Vec<_> = p
                        .iter()
                        .map(|x| F::new((x.value() >> (j * bits)) & ((1u64 << bits) - 1)))
                        .collect();
                    table.transform_slice(&mut d);
                    if h + 1 == halves && j + 1 == levels {
                        assert_eq!(d, scratch);
                    }
                    for (half, result) in expected.iter_mut().enumerate() {
                        for ((out, a), b) in
                            result.iter_mut().zip(&d).zip(&key[h * levels + j][half])
                        {
                            *out += *a * *b;
                        }
                    }
                }
            }
            for p in &mut expected {
                table.inverse_transform_slice(p);
            }
            assert_eq!(product, expected);
        }
    }

    #[test]
    fn point_order() {
        let mut row = vec![zero(); 2048];
        for (j, x) in row.iter_mut().enumerate() {
            *x = F::new(((j & 1) + 2 * ((j >> 1) & 1)) as u64);
        }
        let symbols = encode(row, 11, 4);
        let mut root = F::new(1753635133440165772);
        for _ in 0..19 {
            root = root * root;
        }
        let mut x = F::new(1);
        for i in 0usize..8192 {
            let index = i.reverse_bits() >> (usize::BITS - 13);
            assert_eq!(symbols[index].value(), (x + x * x * F::new(2)).value());
            x *= root;
        }
    }

    #[test]
    fn rotation_row_boundaries() {
        for k in 0..3 * ROW {
            let expected = (k < D * N).then_some((k / N, k % N));
            assert_eq!(kernel::row_position(48 + k / ROW, k % ROW), expected);
            assert_eq!(kernel::row_position(183 + k / ROW, k % ROW), expected);
        }
    }

    #[test]
    fn key_and_switch_rows() {
        for control in 0..D {
            for row in 0..96 {
                let (entry, half) = kernel::blind_entry(control, row);
                assert_eq!(entry, control * 16 + row / 6);
                assert_eq!(half, (row / 3) % 2);
            }
        }
        let mut trace = Trace {
            steps: vec![],
            nonce: [vec![zero(); N]],
            increment: empty(),
            body: zero(),
        };
        for j in 0..N {
            trace.nonce[0][j] = F::new(match j {
                0 => 0,
                1 => MODULUS - 1,
                2 => MODULUS - 2,
                _ => (j as u64).wrapping_mul(0x9e3779b97f4a7c15) % MODULUS,
            });
            for h in 0..2 {
                trace.increment[h][j] = F::new((h * N + j) as u64);
            }
        }
        for k in 0..2 * N {
            let x = trace.nonce[0][k % N].value();
            assert_eq!(trace.coefficients(13, k).value(), k as u64);
            assert_eq!(trace.coefficients(14, k).value(), x);
            for row in 0..13 {
                assert_eq!(trace.coefficients(row, k).value(), (x >> (5 * row)) & 31);
            }
            for row in 0..12 {
                let mask = (1u64 << (5 * (row + 1))) - 1;
                let expected = (x & mask) > ((MODULUS - 1) & mask);
                assert_eq!(trace.borrows(row, k).value(), u64::from(expected));
            }
        }
    }

    #[test]
    fn worker_buffer_is_fully_overwritten() {
        use row_access::{Blind, Borrows, Coefficients, Flags, Switch, Witness, gather};

        let mut key = vec![empty()];
        let mut trace = Trace {
            steps: vec![kernel::pbs::Step {
                before: empty(),
                delta: empty(),
                product: empty(),
            }],
            nonce: [vec![zero(); N]],
            increment: empty(),
            body: zero(),
        };
        for j in 0..N {
            key[0][0][j] = F::new(j as u64 + 7);
            key[0][1][j] = F::new(j as u64 + 19);
            trace.nonce[0][j] = F::new((j as u64) << 1);
            trace.steps[0].delta[0][j] = F::new(if j % 2 == 0 { MODULUS - 1 } else { 5 });
        }
        let mut buf = vec![F::new(12345); 2 * N];
        gather(&Switch(&key), 0, &mut buf);
        assert_eq!(&buf[..N], &key[0][0]);
        assert_eq!(&buf[N..], &key[0][1]);
        gather(&Coefficients(&trace), 14, &mut buf);
        for (j, word) in buf.iter().enumerate() {
            assert_eq!(word.value(), 2 * (j % N) as u64);
        }
        gather(&Borrows(&trace), 0, &mut buf);
        for (j, word) in buf.iter().enumerate() {
            assert_eq!(word.value(), u64::from(j % 16 != 0));
        }
        // One complete control is enough to check the first polynomial.
        let first = &mut buf[..N];
        gather(&Blind(&key), 3, first);
        assert_eq!(first, &key[0][1]);
        gather(&Witness(&trace), 0, first);
        for (j, word) in first.iter().enumerate() {
            assert_eq!(word.value(), if j % 2 == 0 { 0 } else { 5 });
        }
        gather(&Flags(&trace), 0, first);
        for (j, word) in first.iter().enumerate() {
            assert_eq!(word.value(), u64::from(j % 2 == 0));
        }
    }

    #[test]
    fn padded_rows_and_key_switch() {
        let mut trace = Trace {
            steps: vec![Step {
                before: empty(),
                delta: empty(),
                product: empty(),
            }],
            nonce: [vec![zero(); N]],
            increment: empty(),
            body: F::new(11),
        };
        trace.steps[0].delta[1][0] = F::new(MODULUS - 1);
        trace.increment[0][N - 1] = F::new(2);
        trace.nonce[0][0] = F::new(33);
        assert_eq!(trace.flags(3, 0).value(), 1);
        assert_eq!(trace.witness(36, 0).value(), 255);
        assert_eq!(trace.witness(83, ROW - 1).value(), 0);
        for h in 0..2 {
            let a = 17 + h as u64;
            let d = 0x0807060504030201 + h as u64;
            let e = 31 + h as u64;
            trace.steps[0].before[h][1] = F::new(a);
            trace.steps[0].delta[h][1] = F::new(d);
            trace.steps[0].product[h][1] = F::new(e);
            for (l, digit) in d.to_le_bytes().into_iter().enumerate() {
                assert_eq!(trace.witness(24 * h + 3 * l, 1).value(), digit as u64);
            }
            for (kind, value) in [e, a, d + a, d, a + e].into_iter().enumerate() {
                assert_eq!(trace.witness(48 + 6 * kind + 3 * h, 1).value(), value);
            }
            assert_eq!(trace.witness(78 + 3 * h, 1).value(), d);
            assert_eq!(trace.flags(3 * h, 1).value(), 0);
        }
        assert_eq!(trace.coefficients(1, N).value(), 1);
        assert_eq!(trace.borrows(0, N).value(), 1);
        assert_eq!(trace.output()[1], MODULUS - 2);
        assert_eq!(trace.output()[D], 11);
    }

    #[test]
    fn private_word_limits() {
        struct Words(std::vec::IntoIter<u64>);
        impl fold::PrivateWords for Words {
            fn word(&mut self) -> u64 {
                self.0.next().unwrap()
            }
        }
        let mut words = Words(
            vec![
                MODULUS,
                u64::MAX,
                MODULUS,
                MODULUS,
                MODULUS,
                MODULUS - 1,
                MODULUS,
                0,
                12,
                25,
            ]
            .into_iter(),
        );
        let mut out = [99; 3];
        assert!(fold::fill_private(&mut words, &mut out));
        assert_eq!(out, [MODULUS - 1, 0, 12]);
        assert_eq!(words.0.as_slice(), &[25]);
        let mut words =
            Words(vec![3, MODULUS, MODULUS, MODULUS, MODULUS, MODULUS, MODULUS, 4].into_iter());
        assert!(!fold::fill_private(&mut words, &mut out));
        assert_eq!(words.0.as_slice(), &[4]);
        assert_eq!(out, [3, 0, 12]);
    }

    #[test]
    fn private_auxiliary_matches_draw_order() {
        use rand::{RngCore, SeedableRng, rngs::StdRng};
        let mut rng = StdRng::seed_from_u64(73);
        let mut reference = rng.clone();
        for _ in 0..2 {
            let words = sample_auxiliary(&mut rng).unwrap();
            for word in words.iter() {
                let expected = (0..6).map(|_| reference.next_u64()).find(|&x| x < MODULUS);
                assert_eq!(Some(*word), expected);
            }
        }
        assert_eq!(rng.next_u64(), reference.next_u64());
    }

    fn select_first() -> Weights {
        let mut pair = [[[0; 4]; 4]; 2];
        for j in 0..4 {
            pair[0][j][j] = 1;
        }
        pair
    }

    fn parts(stage: StagePlan) -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, usize) {
        let StagePlan::Gamma(r, c, m, s, n) = stage else {
            panic!("missing stage")
        };
        (r, c, m, s, n)
    }

    #[test]
    fn switching_trace_supplies_all_digits_and_borrows() {
        let key = PublicKey {
            blind: vec![],
            switch: vec![],
            table: transform().unwrap(),
        };
        let mut trace = Trace {
            steps: vec![],
            nonce: [(0..N).map(|j| F::new((j as u64 + 1) * 123456789)).collect()],
            increment: empty(),
            body: zero(),
        };
        trace.nonce[0][0] = F::new(MODULUS - 2);
        let pair = Pair::new([0; 1458]).unwrap();
        let stage = StageTrace {
            key: &key,
            pair: &pair,
            trace,
            accumulator: empty(),
        };
        let pads = std::array::from_fn(|j| j as u64);
        assert!(
            stage
                .rotation_stage(&[select_first(); 9], &[0; 744])
                .is_none()
        );
        assert!(stage.switching_stage(&[], &pads).is_none());
        let memory = [0; 32768];
        assert!(
            stage
                .stages_with_queries(&[select_first(); 16], &[], &memory)
                .is_none()
        );
        assert!(
            stage
                .stages_with_queries(&[], &[select_first(); 9], &memory)
                .is_none()
        );
        let mut query = [select_first(); 9];
        // Select column 1020 rather than the first cell.
        for pair in &mut query[..8] {
            pair.swap(0, 1);
        }
        let expected = std::array::from_fn(|i| {
            let k = 1020 + i % 4;
            if i / 4 < 13 {
                stage.trace.coefficients(i / 4, k).value()
            } else {
                stage.trace.borrows(i / 4 - 13, k).value()
            }
        });
        assert_eq!(
            parts(stage.switching_stage(&query, &pads).unwrap()),
            parts(kernel::masked_switching_stage(expected, &pads))
        );
    }

    #[test]
    #[ignore = "full 728-control trace and 186 physical rows, run in release mode"]
    fn streamed_trace_stages() {
        let mut blind = vec![empty(); D * 16];
        blind[0][0][0] = F::new(97);
        blind[15][1][0] = F::new(31);
        let key = PublicKey::new(blind, vec![empty(); 13]).unwrap();
        let mut words = [0; 1458];
        words[0] = MODULUS / 2;
        let pair = Pair::new(words).unwrap();
        let stage = key.stage_trace(&pair);
        let pads: [u64; 744] = std::array::from_fn(|j| j as u64);
        let expected = std::array::from_fn(|j| {
            let (i, k) = (j / 4, j % 4);
            if (84..180).contains(&i) {
                key.blind_word(i - 84, k).value()
            } else {
                stage.trace.witness(i, k).value()
            }
        });
        let mut memory = [u64::MAX; 32768];
        memory[29000..29744].copy_from_slice(&pads);
        let right = std::array::from_fn(|j| MODULUS - 1 - j as u64);
        memory[30000..30100].copy_from_slice(&right);
        let (rotation, switching) = stage
            .stages_with_queries(&[select_first(); 16], &[select_first(); 9], &memory)
            .unwrap();
        // Independently evaluate the full scalar query at the origin.
        // Only its first step also applies the lane map.
        let mut lq = [select_first(); 16];
        lq[0] = [[[0; 4]; 4]; 2];
        lq[0][0][0][0] = 1;
        let (full_l, full_r) = stage.stages_with_queries(&lq, &lq[..9], &memory).unwrap();
        let (fast_l, fast_r) = stage.registered_stages(&memory);
        assert_eq!(parts(fast_l), parts(full_l));
        assert_eq!(parts(fast_r), parts(full_r));
        let mut rng = <rand::rngs::StdRng as rand::SeedableRng>::seed_from_u64(17);
        let coins = super::super::veil::ProofCoins::sample(&mut rng).unwrap();
        let (left, right_row) = stage.multiplicities(&coins).unwrap();
        // Reference follows request order and decodes the coefficient independently.
        let mut l = [0u64; 1534];
        for request in 0..18 {
            let k = request % 9;
            for round in 0..1024 {
                for column in 0..1024 {
                    let x = if round < 728 {
                        stage.trace.steps[round].delta[request / 9][column].value()
                    } else {
                        0
                    };
                    let bytes = x.to_le_bytes();
                    let flag = usize::from(x == MODULUS - 1);
                    let bin = match k {
                        0..=3 => bytes[k] as usize + 256 * flag,
                        4..=7 => 257 + bytes[k] as usize,
                        _ => {
                            513 + 1019 + flag
                                - bytes[4..].iter().map(|b| *b as usize).sum::<usize>()
                        }
                    };
                    l[bin] += 2;
                }
            }
        }
        let mut r = [0u64; 255];
        for (i, base) in [0, 32, 32, 32, 32, 32, 96, 160, 160, 160, 160, 160, 224]
            .into_iter()
            .enumerate()
        {
            for word in &stage.trace.nonce[0] {
                let x = word.value();
                let radix = 32u64.pow(i as u32);
                let digit = (x / radix % 32) as usize;
                let carry = usize::from(x % radix > (MODULUS - 1) % radix);
                r[base + if i == 0 { digit } else { 2 * digit + carry }] += 2;
            }
        }
        for (row, counts, offset, tail) in [
            (&left, l.as_slice(), 0, &coins.first),
            (&right_row, r.as_slice(), 21504, &coins.second),
        ] {
            for (j, &count) in counts.iter().enumerate() {
                let pad = coins.stages.veil.auxiliary[offset + j];
                assert_eq!(row[j], (F::new(pad) + F::new(count)).value());
            }
            assert_eq!(&row[counts.len()..], &tail[counts.len()..]);
        }
        let (aux, sampled_l, sampled_r) = stage.sample_stages(&mut rng).unwrap();
        let (direct_l, direct_r) = stage.registered_stages(&aux);
        assert_eq!(parts(sampled_l), parts(direct_l));
        assert_eq!(parts(sampled_r), parts(direct_r));
        fn complete(mut plan: impl kernel::DrawPlan, count: usize) {
            let mut draws = Vec::new();
            for i in 0..count + 4 {
                let (next, extra, _) = plan.next(&draws).unwrap();
                if i == count + 2 {
                    assert_eq!(extra.len(), 7663);
                }
                draws.push(vec![i as u64; 4]);
                plan = next;
            }
            assert!(plan.next(&draws).is_none());
        }
        let job = super::super::veil::VeilJob::sample(&mut rng).unwrap();
        let (first, second) = job.stages(&stage);
        complete(first, 186);
        complete(second, 25);
        assert_eq!(expected[84 * 4], 97);
        assert_eq!(expected[177 * 4], 31);
        assert_eq!(
            parts(rotation),
            parts(kernel::masked_rotation_stage(expected, &pads))
        );
        let small = std::array::from_fn(|j| {
            if j / 4 < 13 {
                stage.trace.coefficients(j / 4, j % 4).value()
            } else {
                stage.trace.borrows(j / 4 - 13, j % 4).value()
            }
        });
        assert_eq!(
            parts(switching),
            parts(kernel::masked_switching_stage(small, &right))
        );
    }

    #[test]
    fn switching_root_matches_constant_rows() {
        let ctx = Digest512([37; 64]);
        let rows: Vec<Cipher> = (0..13)
            .map(|r| std::array::from_fn(|_| vec![F::new(r); N]))
            .collect();
        let actual = tree(&Domain::Key.shake(), ctx, row_access::Switch(&rows));
        let hash = |bytes: &[u8]| {
            let mut h = Shake256::default();
            h.update(&[0]);
            h.update(bytes);
            let mut out = [0; 64];
            h.finalize_xof().read(&mut out);
            out
        };
        let mut nodes: Vec<_> = (0u64..2048)
            .map(|i| {
                let mut bytes = b"WHG1".to_vec();
                bytes.extend(ctx.0);
                bytes.extend(i.to_le_bytes());
                bytes.extend(52u64.to_le_bytes());
                for row in 0u64..13 {
                    bytes.extend(row.to_le_bytes().repeat(4));
                }
                hash(&bytes)
            })
            .collect();
        for level in 1..=11 {
            nodes = nodes
                .chunks_exact(2)
                .enumerate()
                .map(|(i, children)| {
                    let mut bytes = vec![1, level];
                    bytes.extend((i as u32).to_le_bytes());
                    bytes.extend(children.concat());
                    hash(&bytes)
                })
                .collect();
        }
        assert_eq!(actual.0, nodes[0]);
    }

    #[test]
    #[ignore = "full 728-control key and six commitment trees, run in release mode"]
    fn full_registration() {
        let mut blind = vec![empty(); D * 16];
        // Noncanonical zero must have the same image as canonical zero.
        blind[0][0][0] = F::new(MODULUS);
        let key = PublicKey::new(blind, vec![empty(); 13]).unwrap();
        let mut words = [0; 1458];
        words[0] = MODULUS / 2;
        let pair = Pair::new(words).unwrap();
        let mut expected = [0; 729];
        expected[D] = 2 * (MODULUS / 8);
        assert_eq!(key.evaluate(&pair), expected);
        let (result, acc) = key.evaluate_with_accumulator(&pair);
        assert_eq!(result, expected);
        assert_eq!(acc[..N], [0; N]);
        assert_eq!(acc[N], MODULUS / 8);
        let saved = key.trace::<true>(&pair);
        assert_eq!(saved.steps.len(), D);
        assert_eq!(saved.output(), expected);
        drop(saved);
        let backend = key.register(TestVerifier);
        use crate::v13::{Command, Response, Service, native::Submission};
        use rand::{SeedableRng, rngs::StdRng};
        // The cross-language registration vector uses exactly this public salt.
        struct FixtureSalt;
        impl rand::CryptoRng for FixtureSalt {}
        impl rand::RngCore for FixtureSalt {
            fn next_u32(&mut self) -> u32 {
                unreachable!()
            }
            fn next_u64(&mut self) -> u64 {
                unreachable!()
            }
            fn fill_bytes(&mut self, buf: &mut [u8]) {
                assert_eq!(buf.len(), 32);
                buf.fill(4);
            }
        }
        let mut service = Service::new(backend, FixtureSalt, 4, 4);
        assert!(service.proving_input(3).is_none());
        let Some(Response::Issued(salt, p)) =
            service.execute::<Submission<()>>(3, Command::Register(pair))
        else {
            panic!("expected the registration packet");
        };
        assert_eq!(salt, [4; 32]);
        assert_eq!(p.plan[..16], p.rotation[..16]);
        assert_ne!(p.plan[0], p.plan[1]);
        assert_ne!(p.switch[0], p.switching[0]);
        // Generated independently by FormalProof4FHE/scripts/v13-registration-vector.py.
        let mut hash = Shake256::default();
        for d in p
            .blind
            .iter()
            .chain(&p.switch)
            .chain(&p.rotation)
            .chain(&p.switching)
            .chain(&p.plan)
        {
            hash.update(&d.0);
        }
        let mut out = [0u8; 64];
        hash.finalize_xof().read(&mut out);
        let hex = out.iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(
            hex,
            concat!(
                "e6034742aed3b4cff27b9a23682bb491a9cc8366bd93c318d6f2a31f26d53b8a",
                "e1b804da6bdb373f48d1e46ff81a2ae026cb9efe3dadb42aff7d79ca209a9728"
            )
        );

        let input = Pair::new(words).unwrap();
        let output = crate::v13::native::ClaimedOutput::new(expected).unwrap();
        let pre = p.public_frames(&input, &output, &acc).unwrap();
        assert_eq!(service.remaining(), 2);
        assert!(service.proving_input(0).is_none());
        assert!(service.proving_input(4).is_none());
        let duplicate = Pair::new([0; 1458]).unwrap();
        assert!(matches!(
            service.execute::<Submission<()>>(3, Command::Register(duplicate)),
            Some(Response::Invalid)
        ));
        assert_eq!(service.remaining(), 0);
        let trace = service.proving_input(3).unwrap().evaluate();
        let mut prover = StdRng::from_seed([65; 32]);
        let attempt = |rng: &mut StdRng| {
            let job = trace.record(rng).unwrap();
            assert_eq!(job.prepared().registration(), (3, salt));
            assert_eq!(job.output().words(), &expected);
            assert!(job.prefix().starts_with(&pre));
            let (_, roots) = kernel::open_replay(job.prefix(), &pre).unwrap();
            assert_eq!(job.prepared().roots(), roots);
            roots[0]
        };
        assert_ne!(attempt(&mut prover), attempt(&mut prover));
        let clock = std::time::Instant::now();
        // Use identical tapes only for this deterministic equivalence test.
        let mut replay = prover.clone();
        let mut replay_cache = prover.clone();
        let mut replay_setup = prover.clone();
        let generated = trace.prove(&mut prover).expect("registered proof");
        let fields = generated.proof;
        eprintln!(
            "registered proof generated in {:?}, {} bytes",
            clock.elapsed(),
            fields.encoded_len()
        );
        assert_eq!(generated.output.words(), &expected);
        let (_, roots) = kernel::open_replay(&fields.prefix, &pre).unwrap();
        for (desc, root) in fields.body.groups.iter().zip(&roots[..3]) {
            assert_eq!(desc.tree, *root);
            assert_eq!((desc.slot, desc.count), (0, 1));
        }
        let wire = fields.to_bytes().unwrap();
        assert_eq!(wire.len(), fields.encoded_len());
        let checked = trace.prove_checked(&mut replay).expect("checked response");
        assert_eq!(checked.output, generated.output);
        assert_eq!(checked.proof.to_bytes().unwrap(), wire);
        let (emitted, verifier) = trace.prove_with_verifier(&mut replay_cache).unwrap();
        assert_eq!(emitted.output, generated.output);
        assert_eq!(emitted.proof.to_bytes().unwrap(), wire);
        assert_eq!(verifier.registration(), (3, salt));
        // Freeze the same installation without passing through the proving stages.
        let standalone = trace
            .record(&mut replay_setup)
            .unwrap()
            .install()
            .unwrap()
            .into_verifier()
            .unwrap();
        verifier.assert_same_installation(&standalone);
        let first = verifier.verify_response(&emitted).unwrap();
        let fresh = standalone.verify_response(&emitted).unwrap();
        assert_eq!(first.rounds.checks, fresh.rounds.checks);
        assert_eq!(first.rounds.exchange, fresh.rounds.exchange);
        assert_eq!(first.prefix, fresh.prefix);
        let next = verifier.verify_response(&checked).unwrap();
        assert_eq!(first.rounds.checks, next.rounds.checks);
        assert_eq!(first.rounds.exchange, next.rounds.exchange);
        assert_eq!(first.prefix, next.prefix);
        let following = rand::RngCore::next_u64(&mut prover);
        assert_eq!(rand::RngCore::next_u64(&mut replay), following);
        assert_eq!(rand::RngCore::next_u64(&mut replay_cache), following);
        assert_eq!(rand::RngCore::next_u64(&mut replay_setup), following);
        let request = crate::v13::native::PlanRequest::from_plan(expected, (), &wire).unwrap();
        assert_eq!(request.proof.fields.to_bytes().unwrap(), wire);
        assert_eq!(service.remaining(), 0);
        assert!(
            service
                .execute::<Submission<()>>(0, Command::Register(input))
                .is_none()
        );
        assert!(service.proving_input(3).is_none());
    }
    struct TestVerifier;
    impl Verifier<()> for TestVerifier {
        type State = Self;
        fn start(&self, _: &PublicKey, _: &Pair, _: &Packet, _: &()) -> Self {
            panic!("registration must not run the verifier")
        }
    }
    impl Program<Query, Vec<u8>> for TestVerifier {
        fn next(self) -> kernel::Next<Self, Query> {
            unreachable!()
        }
        fn resume(self, _: Vec<u8>) -> Self {
            unreachable!()
        }
    }
}
