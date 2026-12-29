//! Public preprocessing for PQ128 SHAKE256 unit-column V16 and V17.
//!
//! Rebuild both groups from the stored NTT words without a trace, a random
//! generator, or a prover setup. This scalar path favors a small verification
//! boundary. It releases each group's codewords as soon as the tree is built.
//! The caller authenticates the public keys and chooses the profile.

use super::*;
use algebra::{Goldilocks, GoldilocksExtension6};

type P = pcs::matrix_weighted::whir::Parameters<Goldilocks, GoldilocksExtension6>;

/// Trusted verifier material and the eight public hash answers in
/// `HayatePreprocess.request` order. The answers cover the descriptor, four
/// matrix roles, main inner WHIR, outer LiftWHIR, and switching WHIR.
pub struct PublicSetup {
    /// Use with the existing V16 and V17 verification entry points.
    pub verifier: VerifierSetup<Digest512>,
    /// A deployment can retain these digests to check its parameter inventory.
    pub parameters: [Digest512; 8],
}

fn shape(bundle: &ProfileParameters<P>) -> Result<usize, Error> {
    if !bundle.is_pq128_whir() {
        return Err(error(
            "expected the PQ128 SHAKE256 WHIR profile and role schedules",
        ));
    }
    let (extra, _) = expansion(bundle.profile().specification().blowup)
        .ok_or_else(|| error("unsupported PQ128 blowup"))?;
    Ok(extra)
}

fn valid_gadget(g: &NTTGadgetRLWE<Goldilocks>, bits: u32, digits: usize) -> bool {
    if g.basis().bits() != bits || g.data().len() != digits {
        return false;
    }
    let mut i = 0;
    while i < digits {
        let ct = &g.data()[i];
        if ct.a_slice().len() != 1024 || ct.b_slice().len() != 1024 {
            break;
        }
        i += 1;
    }
    i == digits
}

fn valid_key(br: &[NTTRGSW<Goldilocks>], ks: &[NTTGadgetRLWE<Goldilocks>]) -> bool {
    if br.len() != 728 || ks.len() != 1 || !valid_gadget(&ks[0], 5, 13) {
        return false;
    }
    let mut j = 0;
    while j < br.len() {
        if !valid_gadget(br[j].c_neg_s_m(), 8, 8) || !valid_gadget(br[j].c_m(), 8, 8) {
            break;
        }
        j += 1;
    }
    j == br.len()
}

fn rotation_cell(
    br: &[NTTRGSW<Goldilocks>],
    j: usize,
    right: bool,
    digit: usize,
    b: bool,
    i: usize,
) -> Goldilocks {
    let g = if right {
        br[j].c_m()
    } else {
        br[j].c_neg_s_m()
    };
    let ct = &g.data()[digit];
    if b { ct.b_slice()[i] } else { ct.a_slice()[i] }
}

fn switch_cell(ks: &[NTTGadgetRLWE<Goldilocks>], digit: usize, b: bool, i: usize) -> Goldilocks {
    let ct = &ks[0].data()[digit];
    if b { ct.b_slice()[i] } else { ct.a_slice()[i] }
}

// The coefficient recursion visits low bits first. The domain recursion
// visits high bits first and emits values in bit-reversed order.
fn coefficients<F: Field>(row: &mut [F], start: usize, n: usize) {
    if n <= 1 {
        return;
    }
    let half = n / 2;
    let mid = start + half;
    coefficients(row, start, half);
    coefficients(row, mid, half);
    let mut i = 0;
    while i < half {
        row[mid + i] = row[mid + i] - row[start + i];
        i += 1;
    }
}

fn transform<F: Field>(row: &mut [F], start: usize, n: usize, stride: usize, roots: &[F]) {
    if n <= 1 {
        return;
    }
    let half = n / 2;
    let mid = start + half;
    let mut i = 0;
    while i < half {
        let a = row[start + i];
        let b = row[mid + i];
        row[start + i] = a + b;
        row[mid + i] = (a - b) * roots[stride * i];
        i += 1;
    }
    transform(row, start, half, stride * 2, roots);
    transform(row, mid, half, stride * 2, roots);
}

fn encode<F: Field>(mut row: Vec<F>, roots: &[F], zero: F) -> Vec<F> {
    let length = row.len();
    coefficients(&mut row, 0, length);
    let size = 2 * roots.len();
    while row.len() < size {
        row.push(zero);
    }
    transform(&mut row, 0, size, 1, roots);
    row
}

fn powers<F: Field>(bits: usize, mut omega: F, mut x: F) -> Vec<F> {
    let mut k = bits;
    while k < 32 {
        omega = omega * omega;
        k += 1;
    }
    let n = 1usize << (bits - 1);
    let mut roots = Vec::with_capacity(n);
    while roots.len() < n {
        roots.push(x);
        x = x * omega;
    }
    roots
}

fn key_row<F: Field, G: Fn(usize, bool, usize, bool, usize) -> F>(
    lifted: bool,
    row: usize,
    zero: F,
    get: &G,
) -> Vec<F> {
    let length = if lifted { 262144 } else { 2048 };
    let mut values = Vec::with_capacity(length);
    let mut i = 0;
    while i < length {
        let v = if lifted {
            let table = row / 6;
            let round = 256 * (row % 3) + i / 1024;
            if round < 728 {
                get(round, table >= 8, table % 8, row % 6 >= 3, i % 1024)
            } else {
                zero
            }
        } else {
            get(0, false, row, i >= 1024, i % 1024)
        };
        values.push(v);
        i += 1;
    }
    values
}

fn codewords<F: Field, G: Fn(usize, bool, usize, bool, usize) -> F>(
    lifted: bool,
    zero: F,
    roots: &[F],
    get: &G,
) -> Vec<Vec<F>> {
    let width = if lifted { 96 } else { 13 };
    let mut rows = Vec::with_capacity(width);
    let mut i = 0;
    while i < width {
        let row = key_row(lifted, i, zero, get);
        rows.push(encode(row, roots, zero));
        i += 1;
    }
    rows
}

type Stamp = [u8; 64];

fn leaf<F: Field, V: Fn(F) -> u64, H: FnMut(&[u8]) -> Stamp>(
    lifted: bool,
    context: &Stamp,
    rows: &[Vec<F>],
    index: usize,
    word: &V,
    hash: &mut H,
) -> Stamp {
    let mut bytes = Vec::with_capacity(84 + 8 * rows.len());
    if lifted {
        bytes.extend_from_slice(b"LWH1");
    } else {
        bytes.extend_from_slice(b"WHG1");
    }
    bytes.extend_from_slice(context);
    bytes.extend_from_slice(&(index as u64).to_le_bytes());
    bytes.extend_from_slice(&(rows.len() as u64).to_le_bytes());
    let mut r = 0;
    while r < rows.len() {
        let value = word(rows[r][index]);
        bytes.extend_from_slice(&value.to_le_bytes());
        r += 1;
    }
    hash(&bytes)
}

fn parent<H: FnMut(&[u8]) -> Stamp>(
    level: usize,
    index: usize,
    left: &Stamp,
    right: &Stamp,
    hash: &mut H,
) -> Stamp {
    let mut bytes = Vec::with_capacity(134);
    bytes.push(1);
    bytes.push(level as u8);
    bytes.extend_from_slice(&(index as u32).to_le_bytes());
    bytes.extend_from_slice(left);
    bytes.extend_from_slice(right);
    hash(&bytes)
}

fn bind_root<H: FnMut(&[u8]) -> Stamp>(
    lifted: bool,
    context: &Stamp,
    tree: &Stamp,
    slot: usize,
    size: usize,
    hash: &mut H,
) -> Stamp {
    let mut bytes = Vec::with_capacity(183);
    let tag: &[u8] = if lifted {
        b"HasteBoots LiftWHIR group bound root v2"
    } else {
        b"HasteBoots WHIR group bound root v1"
    };
    bytes.extend_from_slice(&(tag.len() as u64).to_le_bytes());
    bytes.extend_from_slice(tag);
    bytes.extend_from_slice(context);
    bytes.extend_from_slice(tree);
    bytes.extend_from_slice(&(slot as u32).to_le_bytes());
    bytes.extend_from_slice(&(size as u32).to_le_bytes());
    hash(&bytes)
}

// Depth first so only the current branch needs live Merkle state.
fn subtree<F: Field, V: Fn(F) -> u64, H: FnMut(&[u8]) -> Stamp>(
    lifted: bool,
    context: &Stamp,
    rows: &[Vec<F>],
    height: usize,
    index: usize,
    word: &V,
    hash: &mut H,
) -> Stamp {
    if height == 0 {
        return leaf(lifted, context, rows, index, word, hash);
    }
    let left = subtree(lifted, context, rows, height - 1, 2 * index, word, hash);
    let right = subtree(lifted, context, rows, height - 1, 2 * index + 1, word, hash);
    parent(height, index, &left, &right, hash)
}

fn slots<H: FnMut(&[u8]) -> Stamp>(
    lifted: bool,
    context: &Stamp,
    tree: &Stamp,
    hash: &mut H,
) -> Vec<Stamp> {
    let size = if lifted { 16 } else { 13 };
    let mut roots = Vec::with_capacity(size);
    let mut i = 0;
    while i < size {
        roots.push(bind_root(lifted, context, tree, i, size, hash));
        i += 1;
    }
    roots
}

fn group<
    F: Field,
    V: Fn(F) -> u64,
    G: Fn(usize, bool, usize, bool, usize) -> F,
    H: FnMut(&[u8]) -> Stamp,
>(
    lifted: bool,
    context: &Stamp,
    extra: usize,
    constants: (F, F, F),
    get: &G,
    word: &V,
    hash: &mut H,
) -> Vec<Stamp> {
    let bits = if lifted { 18 + extra } else { 11 + extra };
    let (zero, one, omega) = constants;
    let roots = powers(bits, omega, one);
    let rows = codewords(lifted, zero, &roots, get);
    let tree = subtree(lifted, context, &rows, bits, 0, word, hash);
    slots(lifted, context, &tree, hash)
}

fn key_roots<
    F: Field,
    V: Fn(F) -> u64,
    B: Fn(usize, bool, usize, bool, usize) -> F,
    K: Fn(usize, bool, usize, bool, usize) -> F,
    H: FnMut(&[u8]) -> Stamp,
>(
    parameters: &[Stamp; 8],
    extra: usize,
    constants: (F, F, F),
    br: B,
    ks: K,
    word: V,
    hash: &mut H,
) -> (Vec<Stamp>, Vec<Stamp>) {
    let main = group(true, &parameters[6], extra, constants, &br, &word, hash);
    let key = group(false, &parameters[7], extra, constants, &ks, &word, hash);
    (main, key)
}

fn expansion(blowup: usize) -> Option<(usize, usize)> {
    match blowup {
        2 => Some((1, 576)),
        4 => Some((2, 254)),
        8 => Some((3, 168)),
        _ => None,
    }
}

enum Parameter {
    Profile,
    Matrix(usize),
    Inner(usize),
    Lifted,
}

// Keep the inventory and both groups in one computation. In particular,
// parameter digests never come from the proof or an untrusted cache.
fn provision<
    F: Field,
    V: Fn(F) -> u64,
    B: Fn(usize, bool, usize, bool, usize) -> F,
    K: Fn(usize, bool, usize, bool, usize) -> F,
    A: FnMut(Parameter) -> Stamp,
    H: FnMut(&[u8]) -> Stamp,
>(
    extra: usize,
    constants: (F, F, F),
    br: B,
    ks: K,
    word: V,
    parameter: &mut A,
    hash: &mut H,
) -> ([Stamp; 8], Vec<Stamp>, Vec<Stamp>) {
    let parameters = [
        parameter(Parameter::Profile),
        parameter(Parameter::Matrix(0)),
        parameter(Parameter::Matrix(1)),
        parameter(Parameter::Matrix(2)),
        parameter(Parameter::Matrix(3)),
        parameter(Parameter::Inner(0)),
        parameter(Parameter::Lifted),
        parameter(Parameter::Inner(2)),
    ];
    let (main, key) = key_roots(&parameters, extra, constants, br, ks, word, hash);
    (parameters, main, key)
}

fn hash(bytes: &[u8]) -> Stamp {
    let mut h = <Shake256Hash as Hash>::new();
    h.update_hash_value(bytes);
    h.output_reset().0
}

fn digests<const N: usize>(roots: Vec<Stamp>) -> Result<[Digest512; N], Error> {
    let roots: [Stamp; N] = roots
        .try_into()
        .map_err(|_| error("incorrect public root count"))?;
    Ok(roots.map(Digest512))
}

/// Compute a verifier setup from authenticated public key words. The gate
/// count and all proof bytes are independent of this computation.
pub fn preprocess_pq128_verifier(
    bundle: &ProfileParameters<P>,
    br: &[NTTRGSW<Goldilocks>],
    ks: &[NTTGadgetRLWE<Goldilocks>],
) -> Result<PublicSetup, Error> {
    let extra = shape(bundle)?;
    if !valid_key(br, ks) {
        return Err(error("incorrect PQ128 public key shape or radix"));
    }
    let config = Config::new::<Goldilocks>(1024, 728, 8, 5, 1, 1)?;
    let switching = ks::Config::new::<Goldilocks>(1024, 728, 5, 1).map_err(convert)?;
    let pp = bundle.roles();
    let lift = pp[0]
        .lift_parameters()
        .ok_or_else(|| error("expected a lifted rotation key"))?;
    let constants = (
        Goldilocks::new(0),
        Goldilocks::new(1),
        Goldilocks::new(1_753_635_133_440_165_772),
    );
    let (parameters, main, key) = provision(
        extra,
        constants,
        |j, right, digit, b, i| rotation_cell(br, j, right, digit, b, i),
        |_, _, digit, b, i| switch_cell(ks, digit, b, i),
        Goldilocks::value,
        &mut |request| {
            let digest = match request {
                Parameter::Profile => bundle.profile().id(),
                Parameter::Matrix(i) => pp[i].context_digest::<Shake256Hash>(),
                Parameter::Inner(i) => pp[i].whir().context::<Shake256Hash>(),
                Parameter::Lifted => lift.context::<Shake256Hash>(),
            };
            digest.0
        },
        &mut hash,
    );
    let parameters = parameters.map(Digest512);
    let inner = crate::packed_pbs::VerifierSetup {
        config,
        br: bk::PublicKey::pq128(parameters[1], digests(main)?),
        ks: ks::ExpectedKey::pq128(switching, parameters[3], digests(key)?),
        ks_embedded_in_br: None,
    };
    Ok(PublicSetup {
        verifier: VerifierSetup {
            profile_id: parameters[0],
            hash_suite: Shake256Hash::SUITE_ID,
            inner,
        },
        parameters,
    })
}

type Single = pcs::matrix_weighted::whir::Proof<Goldilocks, GoldilocksExtension6, Digest512>;
type Multi =
    pcs::matrix_weighted::whir::MultiRootProof<Goldilocks, GoldilocksExtension6, Digest512>;
type Direct = VirtualGkrProof<Goldilocks, GoldilocksExtension6, Single, Single, Multi, Digest512>;
type Batch =
    BatchedVirtualGkrProof<Goldilocks, GoldilocksExtension6, Single, Single, Multi, Digest512>;
type Prefix =
    PrefixVirtualGkrProof<Goldilocks, GoldilocksExtension6, Single, Single, Multi, Digest512>;
type Wired =
    WiredPrefixVirtualGkrProof<Goldilocks, GoldilocksExtension6, Single, Single, Multi, Digest512>;

fn pq128_gate_count(count: usize, batch_v16: bool) -> bool {
    count > 0 && count <= 1024 && (!batch_v16 || count >= 2)
}

/// A checked profile paired with the verifier data rebuilt for that profile.
/// The caller authenticates the NTT key and selects the public parameters.
/// Only the four unit-column, no-hiding SHAKE256 entry points are exposed.
pub struct Prepared<'a> {
    bundle: &'a ProfileParameters<P>,
    setup: PublicSetup,
}

impl<'a> Prepared<'a> {
    /// Recompute the public roots once, before receiving proofs.
    pub fn new(
        bundle: &'a ProfileParameters<P>,
        br: &[NTTRGSW<Goldilocks>],
        ks: &[NTTGadgetRLWE<Goldilocks>],
    ) -> Result<Self, Error> {
        let setup = preprocess_pq128_verifier(bundle, br, ks)?;
        Ok(Self { bundle, setup })
    }

    /// The parameter digests and public commitments for this verifier.
    pub fn public_setup(&self) -> &PublicSetup {
        &self.setup
    }

    /// Check the single-gate V16 NAND statement.
    pub fn verify_pq128_direct(
        &self,
        statement: &Statement<'_, Goldilocks>,
        proof: &Direct,
    ) -> Result<(), Error> {
        verify_v16_with_hash::<Goldilocks, GoldilocksExtension6, Shake256Hash, P>(
            self.bundle,
            &self.setup.verifier,
            statement,
            proof,
        )
    }

    /// Check 2 to 1024 V16 NAND statements. Use the direct entry for one gate.
    pub fn verify_pq128_batch(
        &self,
        statements: &[Statement<'_, Goldilocks>],
        proof: &Batch,
    ) -> Result<(), Error> {
        if !pq128_gate_count(statements.len(), true) {
            return Err(error("expected 2 to 1024 V16 gates"));
        }
        verify_batch_v16_with_hash::<Goldilocks, GoldilocksExtension6, Shake256Hash, P>(
            self.bundle,
            &self.setup.verifier,
            statements,
            proof,
        )
    }

    /// Check 1 to 1024 V17 NAND statements.
    pub fn verify_pq128_prefix(
        &self,
        statements: &[Statement<'_, Goldilocks>],
        proof: &Prefix,
    ) -> Result<(), Error> {
        if !pq128_gate_count(statements.len(), false) {
            return Err(error("expected 1 to 1024 V17 gates"));
        }
        verify_v17_with_hash::<Goldilocks, GoldilocksExtension6, Shake256Hash, P>(
            self.bundle,
            &self.setup.verifier,
            statements,
            proof,
        )
    }

    /// Check a wired V17 program with 1 to 1024 NAND gates.
    pub fn verify_pq128_wired(
        &self,
        program: &WiredProgram<Goldilocks>,
        proof: &Wired,
    ) -> Result<(), Error> {
        if !pq128_gate_count(program.gates.len(), false) {
            return Err(error("expected 1 to 1024 wired V17 gates"));
        }
        verify_wired_v17_with_hash::<Goldilocks, GoldilocksExtension6, Shake256Hash, P>(
            self.bundle,
            &self.setup.verifier,
            program,
            proof,
        )
    }
}

#[cfg(test)]
mod tests;
