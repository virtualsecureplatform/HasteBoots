//! Native four-lane fold. Each row is consumed in place in low-bit-first order.
use algebra::modulus::GoldilocksModulus;
use algebra::reduce::{AddReduce, MulReduce};

/// Four raw Goldilocks words in lane order.
pub type Cell = [u64; 4];
/// Matrices for the zero and one children, in row-major order.
pub type Weights = [[Cell; 4]; 2];

#[inline]
pub(super) fn lane_mac(acc: u64, x: u64, y: u64) -> u64 {
    acc.add_reduce(x.mul_reduce(y, GoldilocksModulus), GoldilocksModulus)
}

#[inline]
fn dot(m: &Cell, x: &Cell, acc: u64) -> u64 {
    let a = lane_mac(acc, m[0], x[0]);
    let b = lane_mac(a, m[1], x[1]);
    let c = lane_mac(b, m[2], x[2]);
    lane_mac(c, m[3], x[3])
}

#[inline]
fn combine(pair: &Weights, x: &Cell, y: &Cell) -> Cell {
    [
        dot(&pair[1][0], y, dot(&pair[0][0], x, 0)),
        dot(&pair[1][1], y, dot(&pair[0][1], x, 0)),
        dot(&pair[1][2], y, dot(&pair[0][2], x, 0)),
        dot(&pair[1][3], y, dot(&pair[0][3], x, 0)),
    ]
}

fn round(cells: &mut [Cell], pair: &Weights, count: usize) {
    let mut i = 0;
    while i < count {
        cells[i] = combine(pair, &cells[2 * i], &cells[2 * i + 1]);
        i += 1;
    }
}

/// Evaluate one row. The active prefix halves after each matrix pair.
/// Reject zero cells, an incorrect query depth or more than 2^18 words.
pub fn evaluate(cells: &mut [Cell], query: &[Weights]) -> Option<Cell> {
    if query.len() > 16 || cells.len() != 1usize << query.len() {
        return None;
    }
    let mut active = cells.len();
    let mut i = 0;
    while i < query.len() {
        active /= 2;
        round(cells, &query[i], active);
        i += 1;
    }
    Some(cells[0])
}

pub(super) fn bank<const N: usize, const R: usize>(
    mut rows: [Vec<Cell>; R],
    query: &[Weights],
) -> Option<[u64; N]> {
    if N / 4 != R || N % 4 != 0 {
        return None;
    }
    let mut out = [0; N];
    let mut i = 0;
    while i < R {
        let v = match evaluate(&mut rows[i], query) {
            Some(v) => v,
            None => return None,
        };
        out[4 * i] = v[0];
        out[4 * i + 1] = v[1];
        out[4 * i + 2] = v[2];
        out[4 * i + 3] = v[3];
        i += 1;
    }
    Some(out)
}

pub(super) trait StageRead {
    fn witness(&self, row: usize, column: usize) -> u64;
    fn blind(&self, row: usize, column: usize) -> u64;
    fn coefficient(&self, row: usize, column: usize) -> u64;
    fn borrow(&self, row: usize, column: usize) -> u64;
}

#[inline]
fn source_word<S: StageRead>(source: &S, rotation: bool, row: usize, column: usize) -> u64 {
    if rotation {
        if row < 84 || row >= 180 {
            source.witness(row, column)
        } else {
            source.blind(row - 84, column)
        }
    } else if row < 13 {
        source.coefficient(row, column)
    } else {
        source.borrow(row - 13, column)
    }
}

fn stage_row<S: StageRead>(source: &S, rotation: bool, row: usize, count: usize) -> Vec<Cell> {
    let mut cells = Vec::with_capacity(count);
    let mut j = 0;
    while j < count {
        let k = j * 4;
        cells.push([
            source_word(source, rotation, row, k),
            source_word(source, rotation, row, k + 1),
            source_word(source, rotation, row, k + 2),
            source_word(source, rotation, row, k + 3),
        ]);
        j += 1;
    }
    cells
}

fn stream<S: StageRead, const N: usize>(
    source: &S,
    rotation: bool,
    count: usize,
    query: &[Weights],
) -> Option<[u64; N]> {
    let mut out = [0; N];
    let mut i = 0;
    while i < N / 4 {
        let mut cells = stage_row(source, rotation, i, count);
        let v = match evaluate(&mut cells, query) {
            Some(v) => v,
            None => return None,
        };
        out[4 * i] = v[0];
        out[4 * i + 1] = v[1];
        out[4 * i + 2] = v[2];
        out[4 * i + 3] = v[3];
        i += 1;
    }
    Some(out)
}

pub(super) fn rotation_bank<S: StageRead>(source: &S, query: &[Weights]) -> Option<[u64; 744]> {
    if query.len() != 16 {
        return None;
    }
    stream(source, true, 65536, query)
}

pub(super) fn switching_bank<S: StageRead>(source: &S, query: &[Weights]) -> Option<[u64; 100]> {
    if query.len() != 9 {
        return None;
    }
    stream(source, false, 512, query)
}

/// The first 2^15 realized field words of the job's auxiliary memory.
/// These are field representatives, not raw entropy or oracle challenges.
pub type Auxiliary = [u64; 32768];

fn stage_pads<const N: usize>(memory: &Auxiliary, offset: usize) -> [u64; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        out[i] = memory[offset + i];
        i += 1;
    }
    out
}

pub(super) fn rotation_pads(memory: &Auxiliary) -> [u64; 744] {
    stage_pads(memory, 29000)
}

pub(super) fn switching_pads(memory: &Auxiliary) -> [u64; 100] {
    stage_pads(memory, 30000)
}

// Only for the installed v13 chains. The lane map at their zero point
// retains the first word in the constant coefficient of each quartet.
fn project<S: StageRead, const N: usize>(source: &S, rotation: bool) -> [u64; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N / 4 {
        out[4 * i] = source_word(source, rotation, i, 0);
        i += 1;
    }
    out
}

pub(super) fn rotation_projection<S: StageRead>(source: &S) -> [u64; 744] {
    project(source, true)
}

pub(super) fn switching_projection<S: StageRead>(source: &S) -> [u64; 100] {
    project(source, false)
}

pub(super) trait PrivateWords {
    fn word(&mut self) -> u64;
}

// Separate from Fiat-Shamir. One accepted candidate per auxiliary address.
fn private_word<S: PrivateWords>(rng: &mut S) -> Option<u64> {
    let mut left = 6usize;
    while left != 0 {
        let x = rng.word();
        if x < 18446744069414584321 {
            return Some(x);
        }
        left -= 1;
    }
    None
}

pub(super) fn fill_private<S: PrivateWords, const N: usize>(
    rng: &mut S,
    out: &mut [u64; N],
) -> bool {
    let mut i = 0;
    while i < N {
        let x = match private_word(rng) {
            Some(x) => x,
            None => return false,
        };
        out[i] = x;
        i += 1;
    }
    true
}

/// Add a weighted column of base-field entries into a quartic accumulator.
/// Each lane remains a possibly noncanonical Goldilocks representative until encoding.
pub(super) fn weighted_column<const N: usize, const M: usize>(
    mut acc: Cell,
    weights: &[Cell; N],
    rows: &[u64; M],
    stride: usize,
    column: usize,
) -> Cell {
    let mut i = 0;
    while i < N {
        let x = rows[i * stride + column];
        let w = &weights[i];
        acc = [
            lane_mac(acc[0], w[0], x),
            lane_mac(acc[1], w[1], x),
            lane_mac(acc[2], w[2], x),
            lane_mac(acc[3], w[3], x),
        ];
        i += 1;
    }
    acc
}

#[inline]
fn challenge(draws: &[Vec<u64>], i: usize) -> Cell {
    let x = &draws[i];
    [x[0], x[1], x[2], x[3]]
}

/// Replay supplies gamma, beta, and exactly N complete row challenges.
/// Beta has exponent zero in the registered single-stage banks.
pub(super) fn bank_challenges<const N: usize>(draws: &[Vec<u64>]) -> (Cell, [Cell; N]) {
    let gamma = challenge(draws, 0);
    let mut weights = [[0; 4]; N];
    let mut i = 0;
    while i < N {
        weights[i] = challenge(draws, i + 2);
        i += 1;
    }
    (gamma, weights)
}

fn canonical_cell(x: Cell) -> Cell {
    [
        algebra::modulus::to_canonical_u64(x[0]),
        algebra::modulus::to_canonical_u64(x[1]),
        algebra::modulus::to_canonical_u64(x[2]),
        algebra::modulus::to_canonical_u64(x[3]),
    ]
}

/// Evaluate one diagonal claim of the registered lookup matrix, including
/// all sampled tail positions. Return canonical limbs in the registered basis.
pub fn multiplicity_dot(row: &Auxiliary, weights: &[Cell; 32768]) -> Cell {
    canonical_cell(weighted_column([0; 4], weights, row, 1, 0))
}

/// Complete one masked histogram for the initial commitment. The blind
/// block cancels the row pad against its matching auxiliary pad. All other
/// words, including the sampled tail outside this block, are preserved.
pub fn balance_lookup(aux: &Auxiliary, row: &mut Auxiliary, rotation: bool) {
    let (pad, length, blind) = if rotation {
        (1534, 1534, 32268)
    } else {
        (21759, 255, 32272)
    };
    let mut i = 0;
    while i < 4 {
        let z = lane_mac(aux[pad + i], row[length + i], 0xffff_ffff_0000_0000);
        row[blind + i] = algebra::modulus::to_canonical_u64(z);
        i += 1;
    }
}

/// The lookup vector has two basis blocks beyond the weighted prefix.
fn lookup_limb(row: &Auxiliary, length: usize, blind: usize, j: usize) -> u64 {
    lane_mac(row[length + j], row[blind + j], 1)
}

fn lookup_dot<const N: usize>(row: &Auxiliary, weights: &[Cell; N], blind: usize) -> Cell {
    let pads = [
        lookup_limb(row, N, blind, 0),
        lookup_limb(row, N, blind, 1),
        lookup_limb(row, N, blind, 2),
        lookup_limb(row, N, blind, 3),
    ];
    canonical_cell(weighted_column(pads, weights, row, 1, 0))
}

/// Rotation and switching claims in registration order. The inputs are the
/// first 1534 and 255 coefficients of the respective opening vectors.
pub fn lookup_claims(
    rotation: &Auxiliary,
    switching: &Auxiliary,
    br: &[Cell; 1534],
    ks: &[Cell; 255],
) -> [Cell; 2] {
    [
        lookup_dot(rotation, br, 32268),
        lookup_dot(switching, ks, 32272),
    ]
}

/// Sparse affine form over the registered auxiliary memory.
pub struct GateExpr {
    /// Constant in quartic basis order.
    pub constant: Cell,
    /// Auxiliary word index and quartic coefficient, in circuit order.
    pub terms: Vec<(usize, Cell)>,
}

/// A masked multiplication in the registered circuit.
pub struct Gate {
    /// Left factor.
    pub a: GateExpr,
    /// Right factor.
    pub b: GateExpr,
    /// First auxiliary word of the additive pad.
    pub offset: usize,
}

fn gate_affine(aux: &Auxiliary, expr: &GateExpr) -> Option<Cell> {
    let mut acc = expr.constant;
    let mut i = 0;
    while i < expr.terms.len() {
        let (index, w) = expr.terms[i];
        if index >= 32264 {
            return None;
        }
        let x = aux[index];
        acc = [
            lane_mac(acc[0], w[0], x),
            lane_mac(acc[1], w[1], x),
            lane_mac(acc[2], w[2], x),
            lane_mac(acc[3], w[3], x),
        ];
        i += 1;
    }
    Some(acc)
}

fn gate_cell(aux: &Auxiliary, gate: &Gate) -> Option<Cell> {
    let off = gate.offset;
    if off > 32260 {
        return None;
    }
    let Some(a) = gate_affine(aux, &gate.a) else {
        return None;
    };
    let Some(b) = gate_affine(aux, &gate.b) else {
        return None;
    };
    let pad = [aux[off], aux[off + 1], aux[off + 2], aux[off + 3]];
    Some(super::veil::gate_product(a, b, pad))
}

/// Evaluate the masked gate products and zero the unused suffix.
/// Discard the partially written row on failure.
pub fn raw_gates(aux: &Auxiliary, gates: &[Gate], out: &mut Auxiliary) -> bool {
    if gates.is_empty() || gates.len() > 8066 {
        return false;
    }
    let mut i = 0;
    while i < gates.len() {
        let Some(cell) = gate_cell(aux, &gates[i]) else {
            return false;
        };
        out[4 * i] = cell[0];
        out[4 * i + 1] = cell[1];
        out[4 * i + 2] = cell[2];
        out[4 * i + 3] = cell[3];
        i += 1;
    }
    let mut j = 4 * i;
    while j < 32768 {
        out[j] = 0;
        j += 1;
    }
    true
}

/// Install the ledger correction after computing the gate products.
/// `mask` is the auxiliary word offset of the final gate's pad.
/// `last_gate` is its zero-based gate index. Reject out-of-layout
/// addresses before changing any word.
pub fn balance_gate(aux: &Auxiliary, gate: &mut Auxiliary, mask: usize, last_gate: usize) -> bool {
    if mask > 32260 || last_gate >= 8066 {
        return false;
    }
    let mut i = 0;
    while i < 4 {
        let diff = lane_mac(aux[mask + i], aux[32264 + i], 0xffff_ffff_0000_0000);
        let adj = lane_mac(diff, gate[4 * last_gate + i], 0xffff_ffff_0000_0000);
        gate[32276 + i] = algebra::modulus::to_canonical_u64(adj);
        i += 1;
    }
    true
}

/// Evaluate and balance a registered gate row. Derive both correction
/// addresses from the same circuit used for the products. Discard the
/// scratch row on failure.
pub fn gate_row(aux: &Auxiliary, gates: &[Gate], out: &mut Auxiliary) -> bool {
    if !raw_gates(aux, gates, out) {
        return false;
    }
    let last = gates.len() - 1;
    balance_gate(aux, out, gates[last].offset, last)
}

fn gate_ledger(row: &Auxiliary, equations: &[GateExpr], lin: Cell) -> Option<Cell> {
    let mut acc = [0; 4];
    let mut i = equations.len();
    while i > 0 {
        i -= 1;
        let Some(value) = gate_affine(row, &equations[i]) else {
            return None;
        };
        acc = super::veil::gate_product(lin, acc, value);
    }
    Some(acc)
}

/// Construct the balanced row and the first gate batch claim. Supply the
/// gate terms of each ledger equation in circuit order with zero constant.
/// The linear challenge is independent of later sumcheck challenges.
/// Discard the scratch row if the function returns None.
pub fn gate_claim(
    aux: &Auxiliary,
    gates: &[Gate],
    equations: &[GateExpr],
    lin: Cell,
    out: &mut Auxiliary,
) -> Option<Cell> {
    if !gate_row(aux, gates, out) {
        return None;
    }
    let Some(acc) = gate_ledger(out, equations, lin) else {
        return None;
    };
    let base = 4 * (gates.len() - 1);
    let pad = [
        lookup_limb(out, base, 32276, 0),
        lookup_limb(out, base, 32276, 1),
        lookup_limb(out, base, 32276, 2),
        lookup_limb(out, base, 32276, 3),
    ];
    Some(super::veil::gate_product(lin, acc, pad))
}

pub(super) fn gate_difference(x: Cell, y: Cell) -> Cell {
    canonical_cell([
        lane_mac(x[0], y[0], 0xffff_ffff_0000_0000),
        lane_mac(x[1], y[1], 0xffff_ffff_0000_0000),
        lane_mac(x[2], y[2], 0xffff_ffff_0000_0000),
        lane_mac(x[3], y[3], 0xffff_ffff_0000_0000),
    ])
}

fn gate_expand(table: &mut [Cell; 2048], width: usize, z: Cell) {
    let mut j = 0;
    while j < width {
        let old = table[j];
        let right = super::veil::gate_product(old, z, [0; 4]);
        table[j] = gate_difference(old, right);
        table[width + j] = right;
        j += 1;
    }
}

/// Fill the equality table for the eleven registered gate challenges.
/// The first challenge controls the low bit of the gate index.
pub fn gate_weights(z: &[Cell; 11], table: &mut [Cell; 2048]) {
    table[0] = [1, 0, 0, 0];
    let mut width = 1;
    let mut i = 0;
    while i < 11 {
        gate_expand(table, width, z[i]);
        width *= 2;
        i += 1;
    }
}

fn gate_pad(row: &Auxiliary, off: usize) -> Cell {
    [row[off], row[off + 1], row[off + 2], row[off + 3]]
}

// The initial commitment uses the blank comparison messages. Each
// nonempty gate multiplies two negated pads, so their signs cancel.
#[inline]
fn initial_top(first: usize, masks: usize, slot: usize, j: usize) -> (usize, usize, usize) {
    let x = first + 28 * slot;
    let l = if j == 3 { 5 } else { j };
    let r = if j == 1 {
        2
    } else if j < 3 {
        3
    } else if j == 3 {
        6
    } else {
        5
    };
    (x + 4 * l, x + 4 * r, masks + 20 * slot + 4 * j)
}

#[inline]
fn initial_inner(first: usize, row: usize, j: usize) -> (usize, usize, usize) {
    let x = first + 28 * row;
    let r = if j == 1 { 2 } else { 3 };
    (x + 4 * j, x + 4 * r, x + 16 + 4 * j)
}

#[inline]
fn initial_addresses(i: usize) -> Option<(usize, usize, usize)> {
    if i < 90 {
        Some(initial_top(4138, 4642, i / 5, i % 5))
    } else if i < 1170 {
        let k = i - 90;
        Some(initial_inner(5002, k / 3, k % 3))
    } else if i < 1235 {
        let k = i - 1170;
        Some(initial_top(22463, 22827, k / 5, k % 5))
    } else if i < 1625 {
        let k = i - 1235;
        Some(initial_inner(23087, k / 3, k % 3))
    } else {
        None
    }
}

#[inline]
fn initial_cell(aux: &Auxiliary, i: usize) -> Cell {
    match initial_addresses(i) {
        Some((l, r, out)) => {
            super::veil::gate_product(gate_pad(aux, l), gate_pad(aux, r), gate_pad(aux, out))
        }
        None => gate_pad(aux, 4 * i),
    }
}

/// Fourth standalone commitment only. The caller provides a zeroed row.
/// The 120 unused gates copy their additive pads. The final correction
/// cancels the last such pad and the auxiliary blind.
pub(super) fn initial_gate_row(aux: &Auxiliary, out: &mut Auxiliary) -> bool {
    let mut i = 0;
    while i < 1745 {
        let cell = initial_cell(aux, i);
        out[4 * i] = cell[0];
        out[4 * i + 1] = cell[1];
        out[4 * i + 2] = cell[2];
        out[4 * i + 3] = cell[3];
        i += 1;
    }
    balance_gate(aux, out, 6976, 1744)
}

/// Compute the four terminal gate openings from the same circuit and
/// balanced row as gate_claim. Supply the table filled by gate_weights.
pub fn gate_sent(
    aux: &Auxiliary,
    gates: &[Gate],
    row: &Auxiliary,
    table: &[Cell; 2048],
) -> Option<[Cell; 4]> {
    if gates.is_empty() || gates.len() > 2048 {
        return None;
    }
    let mut acc = [[0; 4]; 4];
    let mut i = 0;
    while i < gates.len() {
        let gate = &gates[i];
        if gate.offset > 32260 {
            return None;
        }
        let Some(a) = gate_affine(aux, &gate.a) else {
            return None;
        };
        let Some(b) = gate_affine(aux, &gate.b) else {
            return None;
        };
        let w = table[i];
        acc = [
            super::veil::gate_product(w, a, acc[0]),
            super::veil::gate_product(w, b, acc[1]),
            super::veil::gate_product(w, gate_pad(row, 4 * i), acc[2]),
            super::veil::gate_product(w, gate_pad(aux, gate.offset), acc[3]),
        ];
        i += 1;
    }
    Some(acc)
}

pub(super) fn gate_scale(x: Cell, factor: u64) -> Cell {
    canonical_cell([
        lane_mac(0, x[0], factor),
        lane_mac(0, x[1], factor),
        lane_mac(0, x[2], factor),
        lane_mac(0, x[3], factor),
    ])
}

pub(super) fn gate_add(x: Cell, y: Cell) -> Cell {
    canonical_cell([
        lane_mac(x[0], y[0], 1),
        lane_mac(x[1], y[1], 1),
        lane_mac(x[2], y[2], 1),
        lane_mac(x[3], y[3], 1),
    ])
}

/// Boolean sum before round zero. The constant pad occurs 2048 times,
/// and each positive power occurs 1024 times.
pub fn gate_initial(aux: &Auxiliary, gm: usize, rho: Cell) -> Option<Cell> {
    if gm > 32128 {
        return None;
    }
    let mut acc = gate_pad(aux, gm);
    let mut j = 0;
    while j < 34 {
        acc = gate_add(acc, gate_pad(aux, gm + 4 * j));
        j += 1;
    }
    Some(super::veil::gate_product(
        gate_scale(rho, 1024),
        acc,
        [0; 4],
    ))
}

/// Add the round's cubic mask to the three positive-degree coefficients
/// of the normalized, unmasked sum. Recover the constant from the running
/// claim before sampling this round's challenge.
pub fn gate_message(
    aux: &Auxiliary,
    gm: usize,
    round: usize,
    rho: Cell,
    claim: Cell,
    positive: &[Cell; 3],
) -> Option<[Cell; 4]> {
    if gm > 32128 || round >= 11 {
        return None;
    }
    let off = gm + 4 + 12 * round;
    let scale = gate_scale(rho, 1024_u64 >> round);
    let a = super::veil::gate_product(scale, gate_pad(aux, off), positive[0]);
    let b = super::veil::gate_product(scale, gate_pad(aux, off + 4), positive[1]);
    let c = super::veil::gate_product(scale, gate_pad(aux, off + 8), positive[2]);
    let twice = gate_difference(gate_difference(gate_difference(claim, a), b), c);
    Some([gate_scale(twice, 0x7fff_ffff_8000_0001), a, b, c])
}

/// Advance the running claim only after the cubic has been absorbed.
pub fn gate_next(message: &[Cell; 4], challenge: Cell) -> Cell {
    super::veil::horner(
        challenge, message[0], message[1], message[2], message[3], [0; 4],
    )
}

/// Scratch space for the eleven rounds. Each row holds the two affine
/// factors, their unmasked product and the equality weight, in that order.
pub type GateTable = [[Cell; 4]; 2048];

/// Initialize from the equality weights at the verifier point r.
/// Discard the scratch table on failure.
pub fn gate_start(
    aux: &Auxiliary,
    gates: &[Gate],
    weights: &[Cell; 2048],
    table: &mut GateTable,
) -> bool {
    if gates.is_empty() || gates.len() > 2048 {
        return false;
    }
    let mut i = 0;
    while i < 2048 {
        let w = weights[i];
        if i < gates.len() {
            let gate = &gates[i];
            let Some(a) = gate_affine(aux, &gate.a) else {
                return false;
            };
            let Some(b) = gate_affine(aux, &gate.b) else {
                return false;
            };
            let a = canonical_cell(a);
            let b = canonical_cell(b);
            table[i] = [a, b, super::veil::gate_product(a, b, [0; 4]), w];
        } else {
            table[i] = [[0; 4], [0; 4], [0; 4], w];
        }
        i += 1;
    }
    true
}

fn gate_pair(acc: [Cell; 3], lo: &[Cell; 4], hi: &[Cell; 4]) -> [Cell; 3] {
    let da = gate_difference(hi[0], lo[0]);
    let db = gate_difference(hi[1], lo[1]);
    let de = gate_difference(hi[3], lo[3]);
    let q0 = gate_difference(super::veil::gate_product(lo[0], lo[1], [0; 4]), lo[2]);
    let end = gate_difference(super::veil::gate_product(hi[0], hi[1], [0; 4]), hi[2]);
    let q2 = super::veil::gate_product(da, db, [0; 4]);
    let q1 = gate_difference(gate_difference(end, q0), q2);
    let linear = super::veil::gate_product(de, q0, acc[0]);
    let quadratic = super::veil::gate_product(de, q1, acc[1]);
    [
        super::veil::gate_product(lo[3], q1, linear),
        super::veil::gate_product(lo[3], q2, quadratic),
        super::veil::gate_product(de, q2, acc[2]),
    ]
}

/// Accumulate only the three positive degrees of the current round.
pub fn gate_positive(table: &GateTable, round: usize) -> Option<[Cell; 3]> {
    if round >= 11 {
        return None;
    }
    let count = 1024_usize >> round;
    let mut acc = [[0; 4]; 3];
    let mut i = 0;
    while i < count {
        acc = gate_pair(acc, &table[2 * i], &table[2 * i + 1]);
        i += 1;
    }
    Some(acc)
}

fn gate_line(x: Cell, y: Cell, z: Cell) -> Cell {
    super::veil::gate_product(z, gate_difference(y, x), x)
}

/// Bind a challenge after absorbing the current message. Only the new
/// active prefix may be read by the following round.
pub fn gate_bind(table: &mut GateTable, round: usize, z: Cell) -> bool {
    if round >= 11 {
        return false;
    }
    let count = 1024_usize >> round;
    let mut i = 0;
    while i < count {
        let lo = table[2 * i];
        let hi = table[2 * i + 1];
        table[i] = [
            gate_line(lo[0], hi[0], z),
            gate_line(lo[1], hi[1], z),
            gate_line(lo[2], hi[2], z),
            gate_line(lo[3], hi[3], z),
        ];
        i += 1;
    }
    true
}

/// Compute the current masked cubic without reading this round's challenge.
pub fn gate_round(
    aux: &Auxiliary,
    gm: usize,
    table: &GateTable,
    round: usize,
    rho: Cell,
    claim: Cell,
) -> Option<[Cell; 4]> {
    let Some(positive) = gate_positive(table, round) else {
        return None;
    };
    gate_message(aux, gm, round, rho, claim, &positive)
}

/// Construct Body::cross in row order, skipping each diagonal. The fourth
/// base row must already include the correction at the gate blind slot.
#[allow(clippy::too_many_arguments)]
pub fn matrix_cross(
    aux: &Auxiliary,
    rotation: &Auxiliary,
    switching: &Auxiliary,
    gate: &Auxiliary,
    aux_weights: &[Cell; 32768],
    br: &[Cell; 1534],
    ks: &[Cell; 255],
    gate_weights: &[Cell; 32768],
) -> [Cell; 12] {
    [
        lookup_dot(aux, br, 32268),
        lookup_dot(aux, ks, 32272),
        multiplicity_dot(aux, gate_weights),
        multiplicity_dot(rotation, aux_weights),
        lookup_dot(rotation, ks, 32272),
        multiplicity_dot(rotation, gate_weights),
        multiplicity_dot(switching, aux_weights),
        lookup_dot(switching, br, 32268),
        multiplicity_dot(switching, gate_weights),
        multiplicity_dot(gate, aux_weights),
        lookup_dot(gate, br, 32268),
        lookup_dot(gate, ks, 32272),
    ]
}

fn tail_entry<const N: usize>(
    weights: &[Cell; N],
    tail: &[u64; 912],
    rows: Option<&[u64; 5700]>,
    k: usize,
) -> Cell {
    let i = 4 * k;
    let acc = [tail[i], tail[i + 1], tail[i + 2], tail[i + 3]];
    let value = match rows {
        None => acc,
        Some(r) => weighted_column(acc, weights, r, 228, k),
    };
    canonical_cell(value)
}

/// Produce the complete canonical VEIL tail in wire order.
pub(super) fn bank_tail<const N: usize>(
    weights: &[Cell; N],
    tail: &[u64; 912],
    rows: Option<&[u64; 5700]>,
) -> Vec<Cell> {
    let mut out = Vec::with_capacity(228);
    let mut k = 0;
    while k < 228 {
        out.push(tail_entry(weights, tail, rows, k));
        k += 1;
    }
    out
}

fn bank_otp<const N: usize>(
    gamma: Cell,
    weights: &[Cell; N],
    memory: &Auxiliary,
    offset: usize,
) -> Cell {
    // Evaluate the four weighted columns with three quartic products.
    let c0 = weighted_column([0; 4], weights, memory, 4, offset);
    let c1 = weighted_column([0; 4], weights, memory, 4, offset + 1);
    let c2 = weighted_column([0; 4], weights, memory, 4, offset + 2);
    let c3 = weighted_column([0; 4], weights, memory, 4, offset + 3);
    let i = offset + 4 * N;
    let pad = [memory[i], memory[i + 1], memory[i + 2], memory[i + 3]];
    super::veil::horner(gamma, c0, c1, c2, c3, pad)
}

/// Compute both payloads from one history and the same registered weights.
pub(super) fn bank_output<const N: usize>(
    draws: &[Vec<u64>],
    memory: &Auxiliary,
    offset: usize,
    tail: &[u64; 912],
    rows: Option<&[u64; 5700]>,
) -> (Cell, Vec<Cell>) {
    let (gamma, weights) = bank_challenges::<N>(draws);
    let otp = bank_otp(gamma, &weights, memory, offset);
    (otp, bank_tail(&weights, tail, rows))
}

/// Base-field coordinates of a degree-bounded registered mask.
pub(super) type MaskWords = [u64; 1048576];

#[inline]
pub(super) fn mask_coefficient<const N: usize>(words: &[u64; N], index: usize) -> Option<Cell> {
    if index >= N / 4 {
        return None;
    }
    let p = 4 * index;
    Some([words[p], words[p + 1], words[p + 2], words[p + 3]])
}

/// One sparse column before folding. Indices may occur more than once.
pub type SparseColumn = Vec<(usize, Cell)>;

fn add_column(out: &mut [Cell; 32768], terms: &SparseColumn, power: Cell) -> bool {
    let mut i = 0;
    while i < terms.len() {
        let (index, weight) = terms[i];
        if index >= 32264 {
            return false;
        }
        out[index] = super::veil::gate_product(power, weight, out[index]);
        i += 1;
    }
    true
}

fn install_blind(out: &mut [Cell; 32768], offset: usize) {
    let mut j = 0;
    while j < 4 {
        let mut unit = [0; 4];
        unit[j] = 1;
        out[offset + j] = unit;
        j += 1;
    }
}

/// Fold the registered columns in ascending powers of the root challenge.
/// The gate column uses blind slot three and the auxiliary column slot zero.
/// Discard scratch on failure.
pub(super) fn fold_columns<const N: usize>(
    columns: &[SparseColumn; N],
    root: Cell,
    gate: bool,
    out: &mut [Cell; 32768],
) -> bool {
    *out = [[0; 4]; 32768];
    let mut power = [1, 0, 0, 0];
    let mut i = 0;
    while i < N {
        if !add_column(out, &columns[i], power) {
            return false;
        }
        power = super::veil::gate_product(power, root, [0; 4]);
        i += 1;
    }
    install_blind(out, if gate { 32276 } else { 32264 });
    true
}

fn append_scaled(out: &mut SparseColumn, terms: &SparseColumn, weight: Cell) {
    let mut j = 0;
    while j < terms.len() {
        let (word, coeff) = terms[j];
        let value = super::veil::gate_product(weight, coeff, [0; 4]);
        out.push((word, value));
        j += 1;
    }
}

fn append_block(out: &mut SparseColumn, offset: usize, weight: Cell) {
    let mut j = 0;
    while j < 4 {
        let mut unit = [0; 4];
        unit[j] = 1;
        let value = super::veil::gate_product(weight, unit, [0; 4]);
        out.push((offset + j, value));
        j += 1;
    }
}

// The linear parts are handled in factor_columns. Accumulate the two
// public constants under the same equality table in circuit order.
pub(crate) fn factor_constants(gates: &[Gate], weights: &[Cell; 2048]) -> Option<(Cell, Cell)> {
    if gates.len() > 2048 {
        return None;
    }
    let mut a = [0; 4];
    let mut b = [0; 4];
    let mut i = 0;
    while i < gates.len() {
        let gate = &gates[i];
        let w = weights[i];
        a = super::veil::gate_product(w, gate.a.constant, a);
        b = super::veil::gate_product(w, gate.b.constant, b);
        i += 1;
    }
    Some((a, b))
}

/// Reuse the final equality table for the linear parts of both factors
/// and the additive mask. Public constants belong to the claims.
pub(super) fn factor_columns(
    gates: &[Gate],
    weights: &[Cell; 2048],
) -> Option<(SparseColumn, SparseColumn, SparseColumn)> {
    if gates.len() > 2048 {
        return None;
    }
    let mut a = Vec::new();
    let mut b = Vec::new();
    let mut mask = Vec::with_capacity(gates.len() * 4);
    let mut i = 0;
    while i < gates.len() {
        let g = &gates[i];
        if g.offset > 32260 {
            return None;
        }
        let w = weights[i];
        append_scaled(&mut a, &g.a.terms, w);
        append_scaled(&mut b, &g.b.terms, w);
        append_block(&mut mask, g.offset, w);
        i += 1;
    }
    Some((a, b, mask))
}

/// The balanced gate row opens the entire padded domain.
pub(super) fn product_column(weights: &[Cell; 2048]) -> SparseColumn {
    let mut out = Vec::with_capacity(8192);
    let mut i = 0;
    while i < 2048 {
        append_block(&mut out, 4 * i, weights[i]);
        i += 1;
    }
    out
}

fn append_cubic(out: &mut SparseColumn, offset: usize, a: Cell, b: Cell, c: Cell) {
    append_block(out, offset, a);
    append_block(out, offset + 4, b);
    append_block(out, offset + 8, c);
}

/// One constant and eleven cubics in the registered sumcheck mask order.
pub(super) fn sumcheck_columns(gm: usize, z: &[Cell; 11]) -> Option<(SparseColumn, SparseColumn)> {
    if gm > 32128 {
        return None;
    }
    let mut eval = Vec::with_capacity(136);
    let mut sum = Vec::with_capacity(136);
    append_block(&mut eval, gm, [1, 0, 0, 0]);
    append_block(&mut sum, gm, [2048, 0, 0, 0]);
    let half = [1024, 0, 0, 0];
    let mut i = 0;
    while i < 11 {
        let off = gm + 4 + 12 * i;
        let x = z[i];
        let square = super::veil::gate_product(x, x, [0; 4]);
        let cube = super::veil::gate_product(square, x, [0; 4]);
        append_cubic(&mut eval, off, x, square, cube);
        append_cubic(&mut sum, off, half, half, half);
        i += 1;
    }
    Some((eval, sum))
}

// Derive the response columns and constants from the public ledger.
// No factor evaluation from the proof appears in either column.
#[allow(clippy::too_many_arguments)]
pub(crate) fn response_columns(
    gates: &[Gate],
    z: &[Cell; 11],
    root: Cell,
    ledger: Cell,
    aux_ledger: SparseColumn,
    gate_ledger: SparseColumn,
    aux: &mut [Cell; 32768],
    gate: &mut [Cell; 32768],
) -> Option<[Cell; 3]> {
    let mut weights = [[0; 4]; 2048];
    gate_weights(z, &mut weights);
    let Some((a, b)) = factor_constants(gates, &weights) else {
        return None;
    };
    let Some((left, right, mask)) = factor_columns(gates, &weights) else {
        return None;
    };
    let product = product_column(&weights);
    let Some((eval, sum)) = sumcheck_columns(28000, z) else {
        return None;
    };
    if !fold_columns(
        &[aux_ledger, left, right, mask, eval, sum],
        root,
        false,
        aux,
    ) {
        return None;
    }
    if !fold_columns(&[gate_ledger, product], root, true, gate) {
        return None;
    }
    Some([ledger, a, b])
}

/// The last gate fixes both balancing blocks. Share each power of the
/// linear challenge across the two sides, even for empty equations.
pub(super) fn ledger_columns(
    gates: &[Gate],
    equations: &[GateExpr],
    auxiliary: &[SparseColumn],
    lin: Cell,
) -> Option<(SparseColumn, SparseColumn)> {
    if gates.is_empty() || gates.len() > 2048 || auxiliary.len() != equations.len() {
        return None;
    }
    let last = gates.len() - 1;
    let offset = gates[last].offset;
    if offset > 32260 {
        return None;
    }
    let mut a = Vec::new();
    let mut g = Vec::new();
    let one = [1, 0, 0, 0];
    append_block(&mut a, offset, gate_difference([0; 4], one));
    append_block(&mut g, last * 4, one);
    let mut power = one;
    let mut i = 0;
    while i < equations.len() {
        power = super::veil::gate_product(power, lin, [0; 4]);
        append_scaled(&mut a, &auxiliary[i], power);
        append_scaled(&mut g, &equations[i].terms, power);
        i += 1;
    }
    Some((a, g))
}

/// One registered contribution. The factor includes the final delta
/// multiplier, so the first group uses delta to the first power.
pub struct LookupTerm {
    /// Destination in the short lookup column.
    pub position: usize,
    /// Power of the lookup challenge for this group.
    pub factor: Cell,
    /// Registered row denominator, required to be nonzero.
    pub denominator: Cell,
}

fn lookup_shift(mut acc: Cell, count: usize, tail: Cell) -> Cell {
    let mut i = 0;
    while i < count {
        acc = super::veil::gate_product(acc, acc, [0; 4]);
        i += 1;
    }
    super::veil::gate_product(acc, tail, [0; 4])
}

/// Fixed addition chain for (2^64 - 2^32 + 1)^4 - 2.
/// Each p_k has exponent 2^k - 1.
fn lookup_inverse(x: Cell) -> Cell {
    let p2 = lookup_shift(x, 1, x);
    let p3 = lookup_shift(p2, 1, x);
    let p4 = lookup_shift(p3, 1, x);
    let p7 = lookup_shift(p4, 3, p3);
    let p14 = lookup_shift(p7, 7, p7);
    let p28 = lookup_shift(p14, 14, p14);
    let p29 = lookup_shift(p28, 1, x);
    let p30 = lookup_shift(p29, 1, x);
    let p34 = lookup_shift(p30, 4, p4);
    let v = lookup_shift(p30, 31, x);
    let v = lookup_shift(v, 31, p29);
    let v = lookup_shift(v, 32, x);
    let v = lookup_shift(v, 3, x);
    let v = lookup_shift(v, 29, p28);
    let v = lookup_shift(v, 33, x);
    let v = lookup_shift(v, 32, p30);
    lookup_shift(v, 35, p34)
}

fn lookup_prefix(terms: &[LookupTerm]) -> (Vec<Cell>, Cell) {
    let mut partial = Vec::with_capacity(terms.len());
    let mut product = [1, 0, 0, 0];
    let mut i = 0;
    while i < terms.len() {
        let t = &terms[i];
        partial.push(super::veil::gate_product(product, t.factor, [0; 4]));
        product = super::veil::gate_product(product, t.denominator, [0; 4]);
        i += 1;
    }
    (partial, product)
}

/// Construct a short lookup column, accumulating overlapping groups.
/// On failure discard the output. The batch product is canonical, so a
/// zero test also catches a denominator supplied in a redundant encoding.
pub fn lookup_weights<const N: usize>(terms: &[LookupTerm], out: &mut [Cell; N]) -> bool {
    let (partial, product) = lookup_prefix(terms);
    if (product[0] | product[1] | product[2] | product[3]) == 0 {
        return false;
    }
    let mut inverse = lookup_inverse(product);
    *out = [[0; 4]; N];
    let mut i = terms.len();
    while i > 0 {
        i -= 1;
        let t = &terms[i];
        let j = t.position;
        if j >= N {
            return false;
        }
        out[j] = super::veil::gate_product(partial[i], inverse, out[j]);
        inverse = super::veil::gate_product(inverse, t.denominator, [0; 4]);
    }
    true
}

/// Consecutive positions in a registered table. Different groups can overlap.
pub struct LookupGroup {
    /// First destination in the short column.
    start: usize,
    /// Row denominators in registration order.
    denominators: Vec<Cell>,
}

fn lookup_group(out: &mut Vec<LookupTerm>, group: &LookupGroup, factor: Cell) {
    let mut i = 0;
    while i < group.denominators.len() {
        out.push(LookupTerm {
            position: group.start + i,
            factor,
            denominator: group.denominators[i],
        });
        i += 1;
    }
}

/// Expand registered groups, advancing the challenge even on empty groups.
/// Requires each group to fit in the short column.
pub fn lookup_terms(groups: &[LookupGroup], delta: Cell) -> Vec<LookupTerm> {
    let mut out = Vec::new();
    let mut factor = [1, 0, 0, 0];
    let mut g = 0;
    while g < groups.len() {
        factor = super::veil::gate_product(factor, delta, [0; 4]);
        lookup_group(&mut out, &groups[g], factor);
        g += 1;
    }
    out
}

impl LookupGroup {
    /// Ensure every destination is representable before expanding the group.
    pub fn new(start: usize, denominators: Vec<Cell>) -> Option<Self> {
        if start > usize::MAX - denominators.len() {
            return None;
        }
        Some(Self {
            start,
            denominators,
        })
    }
}

/// Evaluate z + sum(row[i] * y^i) in reverse column order.
fn lookup_denominator(row: &[u64], y: Cell, z: Cell) -> Cell {
    let mut acc = [0; 4];
    let mut i = row.len();
    while i > 0 {
        i -= 1;
        acc = super::veil::gate_product(y, acc, [row[i], 0, 0, 0]);
    }
    super::veil::gate_product([1, 0, 0, 0], z, acc)
}

impl LookupGroup {
    /// Compress a registered table with its row challenge and selected shift.
    /// A zero denominator is rejected during batch inversion.
    pub fn from_table(start: usize, rows: &[Vec<u64>], y: Cell, z: Cell) -> Option<Self> {
        let mut denominators = Vec::with_capacity(rows.len());
        let mut i = 0;
        while i < rows.len() {
            denominators.push(lookup_denominator(&rows[i], y, z));
            i += 1;
        }
        Self::new(start, denominators)
    }
}

fn lookup_valid(denominators: &[Cell]) -> bool {
    let mut i = 0;
    while i < denominators.len() {
        let d = denominators[i];
        if (d[0] | d[1] | d[2] | d[3]) == 0 {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn lookup_try(
    start: usize,
    rows: &[Vec<u64>],
    y: Cell,
    draw: Cell,
) -> Option<(Cell, LookupGroup)> {
    let z = super::veil::gate_product([1, 0, 0, 0], draw, [0; 4]);
    if (z[0] | z[1] | z[2] | z[3]) == 0 {
        return None;
    }
    let Some(group) = LookupGroup::from_table(start, rows, y, z) else {
        return None;
    };
    if !lookup_valid(&group.denominators) {
        return None;
    }
    Some((z, group))
}

impl LookupGroup {
    /// Try shifts in order. Return the consumed prefix length, canonical
    /// shift and its table, or None if the draw budget is exhausted.
    pub fn select(
        start: usize,
        rows: &[Vec<u64>],
        y: Cell,
        draws: &[Cell],
    ) -> Option<(usize, Cell, Self)> {
        let mut i = 0;
        while i < draws.len() {
            let candidate = lookup_try(start, rows, y, draws[i]);
            i += 1;
            if let Some((z, group)) = candidate {
                return Some((i, z, group));
            }
        }
        None
    }
}

// The first two coordinates select a lane in low-bit-first order.
pub(super) fn terminal_columns(mu: Cell, rho: Cell) -> [Cell; 4] {
    let one = [1, 0, 0, 0];
    let a = gate_difference(one, mu);
    let b = gate_difference(one, rho);
    [
        super::veil::gate_product(a, b, [0; 4]),
        super::veil::gate_product(mu, b, [0; 4]),
        super::veil::gate_product(a, rho, [0; 4]),
        super::veil::gate_product(mu, rho, [0; 4]),
    ]
}

fn terminal_row(columns: &[Cell; 4], i: usize) -> Cell {
    [columns[0][i], columns[1][i], columns[2][i], columns[3][i]]
}

fn terminal_matrix(columns: &[Cell; 4], z: Cell) -> [Cell; 4] {
    let scaled = [
        super::veil::gate_product(z, columns[0], [0; 4]),
        super::veil::gate_product(z, columns[1], [0; 4]),
        super::veil::gate_product(z, columns[2], [0; 4]),
        super::veil::gate_product(z, columns[3], [0; 4]),
    ];
    [
        terminal_row(&scaled, 0),
        terminal_row(&scaled, 1),
        terminal_row(&scaled, 2),
        terminal_row(&scaled, 3),
    ]
}

pub(super) fn terminal_pair(columns: &[Cell; 4], z: Cell) -> Weights {
    [
        terminal_matrix(columns, gate_difference([1, 0, 0, 0], z)),
        terminal_matrix(columns, z),
    ]
}

pub(super) fn terminal_basis() -> [Cell; 4] {
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
}

// The three high rotation bits address [a,b,c,0,a,b,c,0].
// Both halves agree so the last interpolation is the identity.
pub(super) fn rotation_high(a: Cell, b: Cell, c: Cell, x: Cell, y: Cell) -> Cell {
    let lo = gate_line(canonical_cell(a), canonical_cell(b), x);
    let hi = gate_line(canonical_cell(c), [0; 4], x);
    gate_line(lo, hi, y)
}

pub(super) fn rotation_base(i: usize) -> usize {
    if i < 16 { 3 * i } else { 180 + 3 * (i - 16) }
}

fn bank_row<const N: usize>(bank: &[u64; N], i: usize) -> Cell {
    let j = 4 * i;
    [bank[j], bank[j + 1], bank[j + 2], bank[j + 3]]
}

fn bank_value<const N: usize>(bank: &[u64; N], rotation: bool, x: Cell, y: Cell, i: usize) -> Cell {
    if rotation {
        let j = rotation_base(i);
        rotation_high(
            bank_row(bank, j),
            bank_row(bank, j + 1),
            bank_row(bank, j + 2),
            x,
            y,
        )
    } else {
        bank_row(bank, i)
    }
}

fn bank_values<const N: usize>(bank: &[u64; N], rotation: bool, x: Cell, y: Cell) -> Vec<Cell> {
    let count = if rotation { 18 } else { 25 };
    let mut values = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        values.push(bank_value(bank, rotation, x, y, i));
        i += 1;
    }
    values
}

pub(super) fn rotation_values(bank: &[u64; 744], x: Cell, y: Cell) -> Vec<Cell> {
    bank_values(bank, true, x, y)
}

pub(super) fn switching_values(bank: &[u64; 100]) -> Vec<Cell> {
    bank_values(bank, false, [0; 4], [0; 4])
}

// The caller selects a native branch by the final layer's challenge count.
fn final_query(mu: Cell, rho: &[Cell], depth: usize) -> Vec<Weights> {
    let columns = terminal_columns(mu, rho[0]);
    let basis = terminal_basis();
    let mut query = Vec::with_capacity(depth);
    query.push(terminal_pair(&columns, rho[1]));
    let mut i = 2;
    while i <= depth {
        query.push(terminal_pair(&basis, rho[i]));
        i += 1;
    }
    query
}

pub(super) fn rotation_query(mu: Cell, rho: &[Cell]) -> (Vec<Weights>, Cell, Cell) {
    (final_query(mu, rho, 16), rho[17], rho[18])
}

pub(super) fn switching_query(mu: Cell, rho: &[Cell]) -> Vec<Weights> {
    final_query(mu, rho, 9)
}

// Each successful callback consumes its own transcript frame and draw.
pub(super) trait LayerSource {
    fn alpha(&mut self, depth: usize) -> Option<Cell>;
    fn rho(&mut self, depth: usize, round: usize) -> Option<Cell>;
    fn mu(&mut self, depth: usize) -> Option<Cell>;
}

fn collect_rounds<S: LayerSource>(
    source: &mut S,
    depth: usize,
    last: bool,
    mut retained: Vec<Cell>,
) -> Option<Vec<Cell>> {
    let mut round = 0;
    while round < depth {
        let Some(x) = source.rho(depth, round) else {
            return None;
        };
        if last {
            retained.push(x);
        }
        round += 1;
    }
    Some(retained)
}

pub(super) fn collect_layers<S: LayerSource>(
    source: &mut S,
    n: usize,
    first: Cell,
) -> Option<(Cell, Vec<Cell>)> {
    let mut retained = Vec::with_capacity(n);
    let mut mu = first;
    let mut depth = 0;
    while depth < n {
        depth += 1;
        let Some(_) = source.alpha(depth) else {
            return None;
        };
        let Some(rows) = collect_rounds(source, depth, depth == n, retained) else {
            return None;
        };
        retained = rows;
        let Some(x) = source.mu(depth) else {
            return None;
        };
        mu = x;
    }
    Some((mu, retained))
}

/// Online prover for a single lookup chain. Discard the writer on failure.
/// Depth starts at one. Each polynomial is committed before its rho is drawn.
pub trait GkrWriter {
    /// Initialize the chain from the first fold and masking challenges.
    fn start(&mut self, first: Cell, zk: Cell) -> Option<()>;
    /// Start the next layer using its batching challenge.
    fn begin(&mut self, depth: usize, alpha: Cell) -> Option<()>;
    /// Return four cubic coefficients. The first round has no prior claim.
    fn polynomial(&mut self, round: usize, claim: Option<Cell>) -> Option<[Cell; 4]>;
    /// Bind this round’s variable to the sampled sumcheck challenge.
    fn bind(&mut self, rho: Cell) -> Option<()>;
    /// Return four child evaluations per slot in registration order.
    fn children(&mut self) -> Option<Vec<[Cell; 4]>>;
    /// Fold the layer after committing the children.
    fn fold(&mut self, mu: Cell) -> Option<()>;
}

pub(super) trait LayerDraw {
    fn alpha(&mut self) -> Option<Cell>;
    fn rho(&mut self, depth: usize, round: usize, p: [Cell; 4]) -> Option<Cell>;
    fn mu(&mut self, depth: usize, children: Vec<[Cell; 4]>) -> Option<Cell>;
}

pub(super) struct OnlineLayers<C, W> {
    pub cursor: C,
    pub writer: W,
    pub slots: usize,
    pub claim: Option<Cell>,
}

fn claim_matches(p: &[Cell; 4], claim: Cell) -> bool {
    let sum = super::veil::horner([1, 0, 0, 0], p[0], p[1], p[2], p[3], p[0]);
    sum[0] == claim[0] && sum[1] == claim[1] && sum[2] == claim[2] && sum[3] == claim[3]
}

impl<C: LayerDraw, W: GkrWriter> LayerSource for OnlineLayers<C, W> {
    fn alpha(&mut self, depth: usize) -> Option<Cell> {
        let Some(x) = self.cursor.alpha() else {
            return None;
        };
        let Some(()) = self.writer.begin(depth, x) else {
            return None;
        };
        self.claim = None;
        Some(x)
    }

    fn rho(&mut self, depth: usize, round: usize) -> Option<Cell> {
        let Some(p) = self.writer.polynomial(round, self.claim) else {
            return None;
        };
        if let Some(c) = self.claim {
            if !claim_matches(&p, c) {
                return None;
            }
        }
        let Some(x) = self.cursor.rho(depth, round, p) else {
            return None;
        };
        self.claim = Some(gate_next(&p, x));
        let Some(()) = self.writer.bind(x) else {
            return None;
        };
        Some(x)
    }

    fn mu(&mut self, depth: usize) -> Option<Cell> {
        let Some(children) = self.writer.children() else {
            return None;
        };
        if children.len() != self.slots {
            return None;
        }
        let Some(x) = self.cursor.mu(depth, children) else {
            return None;
        };
        let Some(()) = self.writer.fold(x) else {
            return None;
        };
        Some(x)
    }
}

pub(crate) mod chain;
pub(crate) mod fractions;
pub(crate) mod installed;
pub(crate) mod ledger;
pub(crate) mod opening;
