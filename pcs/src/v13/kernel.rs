//! Extraction boundary for the registered Protocol 13 service.
//! This module is also compiled as a standalone crate by the Lean check.

#[path = "body.rs"]
pub mod body;
#[path = "transport.rs"]
pub mod transport;

/// Server-selected 256-bit salt in little-endian order.
pub type Salt = [u8; 32];

/// Disjoint input domains of the shared byte oracle.
pub enum Domain {
    /// Reusable public key.
    Key,
    /// Per-registration commitments.
    Setup(u64, Salt),
    /// All submissions to one registration.
    Online(u64, Salt),
}

/// Bytes absorbed before every oracle message, in tuple order.
pub fn domain_prefix(domain: Domain) -> (u8, Option<([u8; 8], Salt, u8)>) {
    match domain {
        Domain::Key => (0, None),
        Domain::Setup(i, s) => (1, Some((i.to_le_bytes(), s, 0))),
        Domain::Online(i, s) => (1, Some((i.to_le_bytes(), s, 1))),
    }
}

/// Immutable trusted key and deterministic registration and verification operations.
/// P is a pair of ciphertexts, D is the public registration packet, Q a typed submission.
pub trait Backend<P, D, Q> {
    /// Derive the packet from the registered inputs.
    fn packet(&self, domain: Domain, pair: &P) -> D;
    /// Check the full statement header, key and both inputs.
    fn matches_pair(&self, pair: &P, request: &Q) -> bool;
    /// Check a matching submission against the stored packet.
    fn verify(&self, domain: Domain, pair: &P, packet: &D, request: &Q) -> bool;
}

/// Client commands. Neither command supplies a salt.
pub enum Command<P, Q> {
    /// Register on an empty slot.
    Register(P),
    /// Submit to an existing slot.
    Submit(Q),
}

/// A committed operation. Only Install changes a slot.
pub enum Reply {
    /// Install once and publish the salt and packet.
    Install,
    /// Empty submission or duplicate registration.
    Invalid,
    /// Verification result, including a mismatched statement.
    Decision(bool),
}

/// Prepay one raw oracle read, including an unframed or repeated read.
pub fn read(balance: u128) -> Option<u128> {
    balance.checked_sub(2)
}

/// Reserve the whole verifier allowance before inspecting a matching proof.
/// Never refund unused checks, so later admission cannot reveal early exits.
pub fn step<P, D, Q, B: Backend<P, D, Q>>(
    backend: &B,
    balance: u128,
    index: u64,
    salt: Salt,
    current: &mut Option<(P, Salt, D)>,
    command: Command<P, Q>,
) -> Option<(u128, Reply)> {
    match command {
        Command::Register(pair) => match balance.checked_sub(2) {
            None => None,
            Some(rest) => match &*current {
                None => {
                    let packet = backend.packet(Domain::Setup(index, salt), &pair);
                    *current = Some((pair, salt, packet));
                    Some((rest, Reply::Install))
                }
                Some(_) => Some((rest, Reply::Invalid)),
            },
        },
        Command::Submit(request) => match balance.checked_sub(110_580_000_000_001) {
            None => None,
            Some(rest) => match &*current {
                None => Some((rest, Reply::Invalid)),
                Some((pair, stored, packet)) => {
                    let accepted = backend.matches_pair(pair, &request)
                        && backend.verify(Domain::Online(index, *stored), pair, packet, &request);
                    Some((rest, Reply::Decision(accepted)))
                }
            },
        },
    }
}

/// Apply a command to exactly one slot of the fixed registry. An invalid
/// index or insufficient funds stops the interaction without a reply.
pub fn dispatch<P, D, Q, B: Backend<P, D, Q>>(
    backend: &B,
    balance: &mut u128,
    slots: &mut [Option<(P, Salt, D)>],
    index: usize,
    salt: Salt,
    command: Command<P, Q>,
) -> Option<Reply> {
    if index >= slots.len() {
        return None;
    }
    match step(
        backend,
        *balance,
        index as u64,
        salt,
        &mut slots[index],
        command,
    ) {
        Some((rest, reply)) => {
            *balance = rest;
            Some(reply)
        }
        None => None,
    }
}

/// A source tree behind a group of public commitments.
pub enum Tree {
    /// Reusable blind rotation key.
    Blind,
    /// Reusable switching key.
    Switch,
    /// Registered witnesses.
    Witness,
    /// Registered selector flags.
    Flags,
    /// Registered key switching coefficients.
    Coefficients,
    /// Registered radix borrows.
    Borrows,
}

/// Position in a published key or registration packet.
pub enum Section {
    /// Sixteen key roots.
    Blind,
    /// Thirteen key roots.
    Switch,
    /// Eighteen blind rotation roots.
    Rotation,
    /// Twenty-five switching roots.
    Switching,
    /// Twenty-three roots used by the honest plan.
    Plan,
}

/// Exact group binding fields, with fixed-width little-endian suffixes.
pub enum Binding {
    /// LiftWHIR group descriptor.
    Lift(Tree, [u8; 8], [u8; 39], [u8; 4], [u8; 4]),
    /// Plain WHIR group descriptor.
    Plain(Tree, [u8; 8], [u8; 35], [u8; 4], [u8; 4]),
}

fn lift_group(tree: Tree, slot: u32, count: u32) -> Binding {
    Binding::Lift(
        tree,
        39u64.to_le_bytes(),
        *b"HasteBoots LiftWHIR group bound root v2",
        slot.to_le_bytes(),
        count.to_le_bytes(),
    )
}

fn plain_group(tree: Tree, slot: u32, count: u32) -> Binding {
    Binding::Plain(
        tree,
        35u64.to_le_bytes(),
        *b"HasteBoots WHIR group bound root v1",
        slot.to_le_bytes(),
        count.to_le_bytes(),
    )
}

/// Select the tree and the complete descriptor of a public digest.
pub fn binding(section: &Section, index: u32) -> Option<Binding> {
    match section {
        Section::Blind if index < 16 => Some(lift_group(Tree::Blind, index, 16)),
        Section::Switch if index < 13 => Some(plain_group(Tree::Switch, index, 13)),
        Section::Rotation if index < 16 => Some(lift_group(Tree::Witness, index, 23)),
        Section::Rotation if index < 18 => Some(lift_group(Tree::Flags, index - 16, 2)),
        Section::Switching if index < 13 => Some(plain_group(Tree::Coefficients, index, 15)),
        Section::Switching if index < 25 => Some(plain_group(Tree::Borrows, index - 13, 12)),
        Section::Plan if index < 23 => Some(lift_group(Tree::Witness, index, 23)),
        _ => None,
    }
}

/// Two ciphertexts in left, right order. Each contains 728 mask
/// coefficients followed by the body, all canonical Goldilocks words.
pub type Inputs = [u64; 1458];

/// Reject noncanonical physical words before entering the registry.
pub fn canonical<const N: usize>(words: &[u64; N]) -> bool {
    let mut i = 0;
    while i < N {
        if words[i] >= 18446744069414584321 {
            return false;
        }
        i += 1;
    }
    true
}

/// Compare both masks and bodies. All inputs are public.
pub fn same_inputs(left: &Inputs, right: &Inputs) -> bool {
    let mut i = 0;
    while i < 1458 {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Next result or request of a deterministic verification program.
pub enum Next<S, M> {
    /// Finished without making another query.
    Finished(bool),
    /// Suspend on one explicit oracle command.
    Ask(S, M),
}

/// A verifier exposes its next command before it receives the answer.
pub trait Program<M, A>: Sized {
    /// Finish, or supply a pending state and the next command.
    fn next(self) -> Next<Self, M>;
    /// Resume from the pending state after one answer.
    fn resume(self, answer: A) -> Self;
}

/// Source of replies to explicit program requests.
pub trait Oracle<M, A> {
    /// Execute a single command.
    fn answer(&self, message: M) -> A;
}

/// Run at most `budget` commands. No call is made beyond the budget.
/// Finishing immediately after the last permitted answer is allowed.
/// The remaining counter is private to the server.
pub fn interpret<M, A, S: Program<M, A>, O: Oracle<M, A>>(
    oracle: &O,
    mut state: S,
    mut budget: u64,
) -> (bool, u64) {
    loop {
        match state.next() {
            Next::Finished(bit) => return (bit, budget),
            Next::Ask(pending, message) => {
                if budget == 0 {
                    return (false, 0);
                }
                budget -= 1;
                state = pending.resume(oracle.answer(message));
            }
        }
    }
}

/// Apply the fixed verifier limit without publishing the residual counter.
pub fn check<M, A, S: Program<M, A>, O: Oracle<M, A>>(oracle: &O, program: S) -> bool {
    interpret(oracle, program, 110_580_000_000_000).0
}

/// Forward-only read on the same input. None requests a fresh reader.
pub fn skip(same: bool, position: usize, offset: usize) -> Option<usize> {
    if same {
        offset.checked_sub(position)
    } else {
        None
    }
}

/// Public tree dimensions in Protocol 13. The tuple gives leaf depth,
/// physical rows, words per row in one leaf, and the leaf tag.
pub fn geometry(tree: &Tree) -> (u32, usize, usize, [u8; 4]) {
    match tree {
        Tree::Blind => (19, 96, 2, *b"LWH1"),
        Tree::Switch => (11, 13, 4, *b"WHG1"),
        Tree::Witness => (19, 84, 2, *b"LWH1"),
        Tree::Flags => (19, 6, 2, *b"LWH1"),
        Tree::Coefficients => (11, 15, 4, *b"WHG1"),
        Tree::Borrows => (11, 12, 4, *b"WHG1"),
    }
}

/// Location and payload size following the context digest of a leaf.
pub fn leaf_words(location: u64, count: u64) -> ([u8; 8], [u8; 8]) {
    (location.to_le_bytes(), count.to_le_bytes())
}

/// Position and level before both child digests. Parents start at level one.
pub fn parent(level: u8, index: u32) -> ([u8; 2], [u8; 4]) {
    ([1, level], index.to_le_bytes())
}

/// Rounded modulus switch of a canonical Goldilocks coefficient.
pub fn rotation(x: u64) -> u64 {
    let q = 18446744069414584321u128;
    (((x as u128 * 2048 + q / 2) / q) % 2048) as u64
}

/// Comparison flag for the top four bytes of a canonical coefficient.
pub fn top_flag(x: u64) -> bool {
    x / 4294967296 == 4294967295
}

/// Test whether the low digits exceed those of the greatest field residue.
/// The caller supplies 32 raised to the digit count (one through twelve).
pub fn borrow(x: u64, power: u64) -> bool {
    (18446744069414584320 % power) < (x % power)
}

/// Inner commitment contexts of the fixed registered profile.
/// These differ from the role-specific outer transcript digests.
pub fn profile_contexts() -> ([u8; 64], [u8; 64]) {
    (
        [
            192, 93, 77, 88, 17, 229, 27, 214, 78, 60, 176, 121, 205, 4, 27, 84, 183, 232, 103,
            191, 81, 84, 224, 58, 170, 125, 200, 45, 173, 126, 192, 84, 179, 15, 132, 189, 61, 34,
            68, 37, 163, 195, 119, 173, 228, 237, 56, 241, 74, 50, 95, 62, 116, 190, 227, 60, 163,
            22, 118, 223, 211, 5, 131, 16,
        ],
        [
            224, 94, 247, 143, 165, 135, 185, 247, 191, 107, 228, 187, 184, 190, 187, 69, 82, 63,
            92, 230, 85, 182, 205, 186, 156, 28, 96, 222, 223, 235, 230, 221, 157, 218, 79, 168,
            28, 118, 77, 50, 230, 126, 219, 144, 132, 134, 228, 90, 84, 159, 150, 36, 122, 208, 17,
            87, 104, 224, 181, 80, 182, 170, 252, 219,
        ],
    )
}

/// Inverse monomial for the initial NAND rotation.
#[inline]
pub fn inverse_rotation(e: usize) -> usize {
    (2048 - e) % 2048
}

/// Source coefficient and sign for multiplication by X^e modulo X^1024+1.
/// The caller supplies j < 1024 and e < 2048.
#[inline]
pub fn rotation_source(j: usize, e: usize) -> (usize, bool) {
    let src = (2048 + j - e) % 2048;
    (src % 1024, src >= 1024)
}

/// Select the byte or five-bit digit used by both the PBS and the committed rows.
#[inline]
pub fn gadget_digit(x: u64, bits: usize, level: usize) -> u64 {
    let shifted = x >> (bits * level);
    if bits == 8 {
        shifted % 256
    } else {
        shifted % 32
    }
}

/// Map a physical row and a column below 2^18 to a saved rotation and
/// coefficient. The suffix after the final control is zero padding.
#[inline]
pub fn row_position(row: usize, column: usize) -> Option<(usize, usize)> {
    let k = row % 3 * 262144 + column;
    if k < 745472 {
        Some((k / 1024, k % 1024))
    } else {
        None
    }
}

/// Source of a non-padding cell in the two private rotation trees.
pub enum RowSource {
    /// Ciphertext half and byte level.
    Digit(usize, usize),
    /// Ciphertext half and accumulator expression.
    Accumulator(usize, usize),
    /// Raw rotation difference by half.
    Difference(usize),
    /// Comparison flag by half.
    Flag(usize),
}

/// Physical rows 0..84 contain witnesses and 180..186 contain flags.
/// The intervening rows belong to the reusable evaluation key.
#[inline]
pub fn row_source(row: usize) -> RowSource {
    if row < 48 {
        RowSource::Digit(row / 24, (row / 3) % 8)
    } else if row < 78 {
        let n = row - 48;
        RowSource::Accumulator((n % 6) / 3, n / 6)
    } else if row < 84 {
        RowSource::Difference((row - 78) / 3)
    } else {
        RowSource::Flag((row - 180) / 3)
    }
}

/// Flat transformed key entry and output half for an active key cell.
/// The control comes from row_position and the key row is below 96.
#[inline]
pub fn blind_entry(control: usize, row: usize) -> (usize, usize) {
    (16 * control + row / 6, (row % 6) / 3)
}

/// Half and polynomial index for a column in a 2048-element row.
#[inline]
pub fn switch_position(column: usize) -> (usize, usize) {
    (column / 1024, column % 1024)
}

/// Canonical field words retained by key switching.
pub trait SwitchingTrace {
    /// Coefficient of the negated mask.
    fn nonce(&self, j: usize) -> u64;
    /// Coefficient of the switch product.
    fn increment(&self, half: usize, j: usize) -> u64;
}

/// The coefficient tree stores 13 radix-32 levels, the product and the nonce.
#[inline]
pub fn coefficient<T: SwitchingTrace>(trace: &T, row: usize, column: usize) -> u64 {
    let (half, j) = switch_position(column);
    if row == 13 {
        trace.increment(half, j)
    } else {
        let x = trace.nonce(j);
        if row == 14 {
            x
        } else {
            gadget_digit(x, 5, row)
        }
    }
}

/// Borrow rows zero through eleven compare the low 5 through 60 bits.
#[inline]
pub fn borrow_cell<T: SwitchingTrace>(trace: &T, row: usize, column: usize) -> bool {
    let (_, j) = switch_position(column);
    borrow(trace.nonce(j), 1u64 << (5 * (row + 1)))
}

/// One blind rotation control. The accumulator state may also record witness rows.
pub trait RotationRound<A> {
    /// Apply the control at the given position, in ascending key order.
    fn advance(&self, index: usize, state: A) -> A;
}

/// Traverse the 728 controls in the fixed public profile.
pub fn blind_rounds<A, R: RotationRound<A>>(round: &R, mut state: A) -> A {
    let mut i = 0usize;
    while i < 728 {
        state = round.advance(i, state);
        i += 1;
    }
    state
}

/// Local replay preserves the result needed to reconstruct the lookup plan.
pub enum ReplayStep<S, M, T> {
    /// Stop without returning a partial log or issuing another command.
    Reject,
    /// The record must end here.
    Done(T),
    /// The next answer width is determined by the pending program.
    Need(S, M),
}

/// Deterministic collector continuation, independent of the byte source.
pub trait Collector<M, A, T>: Sized {
    /// Inspect the next command before consuming bytes.
    fn step(self) -> ReplayStep<Self, M, T>;
    /// Resume with one complete answer.
    fn resume(self, answer: A) -> Self;
}

/// A local record reader. No oracle calls are made during replay.
pub trait Record<M, A>: Sized {
    /// Require exact exhaustion.
    fn empty(&self) -> bool;
    /// Fail if the complete response is unavailable.
    fn take(self, command: M) -> Option<(Self, A)>;
}

/// Charge each pending command, including starts and empty reads.
/// Keep the local replay allowance separate from the online oracle limit.
pub fn replay_record<M, A, T, S: Collector<M, A, T>, R: Record<M, A>>(
    mut record: R,
    mut state: S,
    mut budget: u64,
) -> (Option<T>, u64) {
    loop {
        match state.step() {
            ReplayStep::Reject => return (None, budget),
            ReplayStep::Done(value) => {
                if record.empty() {
                    return (Some(value), budget);
                }
                return (None, budget);
            }
            ReplayStep::Need(pending, message) => {
                if budget == 0 {
                    return (None, 0);
                }
                budget -= 1;
                match record.take(message) {
                    None => return (None, budget),
                    Some((rest, answer)) => {
                        record = rest;
                        state = pending.resume(answer);
                    }
                }
            }
        }
    }
}

/// Maximum local command allowance needed for an honest registered collector.
pub fn replay_limit() -> u64 {
    35_184_372_088_832
}

fn copy_part(bytes: &[u8], pos: usize, n: usize, mut out: Vec<u8>) -> Vec<u8> {
    let rest = bytes.split_at(pos).1;
    out.extend_from_slice(rest.split_at(n).0);
    out
}

/// Copy one response from a validated replay suffix. The cursor counts
/// physical bytes. Only payload bytes count towards the requested length.
pub fn chunks_take(
    bytes: &[u8],
    mut pos: usize,
    mut avail: usize,
    mut n: usize,
    mut out: Vec<u8>,
) -> (usize, usize, Vec<u8>) {
    while n > avail {
        out = copy_part(bytes, pos, avail, out);
        n -= avail;
        pos += avail;
        pos += 45;
        let rest = bytes.len() - pos;
        avail = if rest > 65536 { 65536 } else { rest };
    }
    out = copy_part(bytes, pos, n, out);
    (pos + n, avail - n, out)
}

fn replay_matches<const N: usize>(bytes: &[u8], expected: [u8; N]) -> bool {
    let mut i = 0;
    while i < N {
        if bytes[i] != expected[i] {
            return false;
        }
        i += 1;
    }
    true
}

// Keep the first occurrence in the registered order. The roots are public.
fn first_root<const N: usize>(bank: &[[u8; 64]; N], i: usize) -> usize {
    let mut j = 0;
    while j < i {
        if replay_matches(&bank[j], bank[i]) {
            return j;
        }
        j += 1;
    }
    i
}

/// Each repeated root contributes four alias checks before the
/// multiplicity equation. Only representatives get lift equations.
pub(crate) fn root_layout<const N: usize>(bank: &[[u8; 64]; N]) -> ([usize; N], usize) {
    let mut roots = [0; N];
    let mut alias_rows = 0;
    let mut i = 0;
    while i < N {
        let rep = first_root(bank, i);
        roots[i] = rep;
        if rep != i {
            alias_rows += 4;
        }
        i += 1;
    }
    (roots, alias_rows)
}

fn replay_header(bytes: &[u8], count: usize) -> bool {
    let fixed = *b"\x01\x1c\0\0\0\0\0\0\0HasteBoots v13 lookup replay";
    if !replay_matches(bytes, fixed) {
        return false;
    }
    replay_matches(bytes.split_at(37).1, (count as u64).to_le_bytes())
}

/// Validate all lookup replay headers without visiting payload bytes.
/// The last frame may be empty only if it is the sole frame.
pub fn valid_replay(bytes: &[u8]) -> bool {
    let mut pos = 0;
    loop {
        let rest = bytes.split_at(pos).1;
        if rest.len() < 45 {
            return false;
        }
        if rest.len() == 45 && pos != 0 {
            return false;
        }
        if rest.len() <= 65581 {
            return replay_header(rest, rest.len() - 45);
        }
        if !replay_header(rest, 65536) {
            return false;
        }
        pos += 65581;
    }
}

/// Four digests must fit before replaying the adaptive collector.
pub fn replay_roots(bytes: &[u8]) -> Option<&[u8]> {
    if bytes.len() < 301 {
        return None;
    }
    if !valid_replay(bytes) {
        return None;
    }
    let payload = bytes.split_at(45).1;
    Some(payload.split_at(256).0)
}

fn same_prefix(bytes: &[u8], public: &[u8]) -> bool {
    if public.len() > bytes.len() {
        return false;
    }
    let mut i = 0;
    while i < public.len() {
        if bytes[i] != public[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn replay_digest(bytes: &[u8]) -> body::Hash {
    let mut hash = [0u8; 64];
    hash.copy_from_slice(bytes);
    hash
}

/// Bind the exact verifier-supplied public frames before reading roots.
/// Preserve the framed suffix for the checked replay cursor.
pub fn open_replay<'a>(bytes: &'a [u8], public: &[u8]) -> Option<(&'a [u8], [body::Hash; 4])> {
    if !same_prefix(bytes, public) {
        return None;
    }
    let suffix = bytes.split_at(public.len()).1;
    match replay_roots(suffix) {
        None => None,
        Some(block) => {
            let (a, rest) = block.split_at(64);
            let (b, rest) = rest.split_at(64);
            let (c, d) = rest.split_at(64);
            Some((
                suffix,
                [
                    replay_digest(a),
                    replay_digest(b),
                    replay_digest(c),
                    replay_digest(d),
                ],
            ))
        }
    }
}

#[inline]
fn emit_block<const N: usize>(mut out: Vec<u8>, bytes: &[u8; N]) -> Vec<u8> {
    out.extend_from_slice(bytes);
    out
}

#[inline]
fn emit_words<const N: usize>(
    mut out: Vec<u8>,
    values: &[u64; N],
    mut i: usize,
    end: usize,
) -> Vec<u8> {
    while i < end {
        out = emit_block(out, &values[i].to_le_bytes());
        i += 1;
    }
    out
}

#[inline]
fn emit_roots<const N: usize>(
    mut out: Vec<u8>,
    values: &[[u8; 64]; N],
    mut i: usize,
    end: usize,
) -> Vec<u8> {
    while i < end {
        out = emit_block(out, &values[i]);
        i += 1;
    }
    out
}

/// Fixed profile sections are generated by Lean. Only the registered
/// roots, statement and final accumulator vary between transcripts.
pub fn public_bytes(
    lead: &[u8; 981],
    middle: &[u8; 144],
    contexts: &[u8; 1089],
    blind: &[[u8; 64]; 16],
    switch: &[[u8; 64]; 13],
    plan: &[[u8; 64]; 23],
    inputs: &[u64; 1458],
    output: &[u64; 729],
    accumulator: &[u64; 2048],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(39437);
    out = emit_block(out, lead);
    out = emit_roots(out, blind, 0, 16);
    out = emit_block(out, middle);
    out = emit_roots(out, switch, 0, 13);
    out = emit_block(out, contexts);
    // Standard bincode length 728 for each mask, then the scalar body.
    out = emit_block(out, &[251, 216, 2]);
    out = emit_words(out, inputs, 0, 729);
    out = emit_block(out, &[251, 216, 2]);
    out = emit_words(out, inputs, 729, 1458);
    out = emit_block(out, &[251, 216, 2]);
    out = emit_words(out, output, 0, 729);
    // Source coefficients, inputs, accumulators, final row.
    out = emit_block(out, &[17]);
    out = emit_roots(out, plan, 0, 17);
    out = emit_block(out, &[2]);
    out = emit_roots(out, plan, 21, 23);
    out = emit_block(out, &[4]);
    out = emit_roots(out, plan, 17, 21);
    out = emit_block(out, &[251, 0, 8]);
    emit_words(out, accumulator, 0, 2048)
}

/// The only fallible allocation in a local replay step. A successful
/// reservation must return an empty buffer with room for the whole answer.
pub trait AnswerBuffer {
    fn reserve(&self, n: usize) -> Option<Vec<u8>>;
}

struct Payload<'a, B> {
    bytes: &'a [u8],
    pos: usize,
    avail: usize,
    left: usize,
    buffers: B,
}

impl<B: AnswerBuffer> Record<usize, Vec<u8>> for Payload<'_, B> {
    fn empty(&self) -> bool {
        self.left == 0
    }

    fn take(mut self, n: usize) -> Option<(Self, Vec<u8>)> {
        if self.left < n {
            return None;
        }
        self.left -= n;
        let Some(answer) = self.buffers.reserve(n) else {
            return None;
        };
        let (pos, avail, bytes) = chunks_take(self.bytes, self.pos, self.avail, n, answer);
        self.pos = pos;
        self.avail = avail;
        Some((self, bytes))
    }
}

/// Start after the four roots of a suffix validated by open_replay.
/// Compute the frame count without rounding the byte length up in usize.
pub fn replay_payload<T, S: Collector<usize, Vec<u8>, T>, B: AnswerBuffer>(
    suffix: &[u8],
    buffers: B,
    state: S,
    budget: u64,
) -> (Option<T>, u64) {
    let frames = 1 + (suffix.len() - 1) / 65581;
    let first = suffix.len() - 45;
    let payload = Payload {
        bytes: suffix,
        pos: 301,
        avail: (if first > 65536 { 65536 } else { first }) - 256,
        left: suffix.len() - 45 * frames - 256,
        buffers,
    };
    replay_record(payload, state, budget)
}

/// Derive the sampler from the completed producer log. The same log
/// is returned to the verifier, without cloning it for the handoff.
pub trait Sampler<X, Q> {
    /// Initialize sampling from the first phase output.
    fn start(self, producer: &X) -> Q;
}

/// Replay the two logs in WhirHonestQueryPhases.capture. The handoff
/// does not consume a command or request a zero-length response.
pub enum Phases<P, F, X, Q> {
    /// The producer is running and the sampler has not started.
    Producer(P, F),
    /// The sampler is running with the producer output retained.
    Sampling(X, Q),
}

impl<X, Y, P, F, Q> Collector<usize, Vec<u8>, (X, Y)> for Phases<P, F, X, Q>
where
    P: Collector<usize, Vec<u8>, X>,
    Q: Collector<usize, Vec<u8>, Y>,
    F: Sampler<X, Q>,
{
    fn step(self) -> ReplayStep<Self, usize, (X, Y)> {
        let (first, second) = match self {
            Self::Producer(producer, factory) => match producer.step() {
                ReplayStep::Reject => return ReplayStep::Reject,
                ReplayStep::Need(pending, n) => {
                    return ReplayStep::Need(Self::Producer(pending, factory), n);
                }
                ReplayStep::Done(first) => {
                    let second = factory.start(&first);
                    (first, second)
                }
            },
            Self::Sampling(first, second) => (first, second),
        };
        match second.step() {
            ReplayStep::Reject => ReplayStep::Reject,
            ReplayStep::Need(pending, n) => ReplayStep::Need(Self::Sampling(first, pending), n),
            ReplayStep::Done(last) => ReplayStep::Done((first, last)),
        }
    }

    fn resume(self, answer: Vec<u8>) -> Self {
        match self {
            Self::Producer(p, f) => Self::Producer(p.resume(answer), f),
            Self::Sampling(x, q) => Self::Sampling(x, q.resume(answer)),
        }
    }
}

/// One verifier or replay command. Messages exclude the session prefix.
pub enum PhaseQuery {
    /// Start a reader. The continuation receives an empty response.
    Start(Vec<u8>),
    /// A byte range of a SHAKE stream, with offset and length.
    Read(Vec<u8>, usize, usize),
    /// The first 64 bytes of the same stream.
    Hash(Vec<u8>),
}

/// A producer or sampler that inspects replies without owning the log.
pub trait PhaseMachine: Sized {
    /// Return a pending command, or finish this phase.
    fn next(self) -> Option<(Self, PhaseQuery)>;
    /// Inspect the exact reply before it moves into the observation log.
    fn resume(self, answer: &[u8]) -> Self;
}

/// Retain observations in arrival order, including repetitions.
pub trait PhaseLog: Sized {
    /// Append a complete response, rejecting on allocation failure.
    fn record(self, query: PhaseQuery, answer: Vec<u8>) -> Option<Self>;
}

/// A single observation in the order consumed by native replay.
pub type Entry = (PhaseQuery, Vec<u8>);

/// Append after a successful reservation.
pub fn push_log(mut log: Vec<Entry>, query: PhaseQuery, answer: Vec<u8>) -> Vec<Entry> {
    log.push((query, answer));
    log
}

/// The reply width depends on the command, including empty reads.
pub fn reply_width(query: &PhaseQuery) -> usize {
    match query {
        PhaseQuery::Start(_) => 0,
        PhaseQuery::Read(_, _, len) => *len,
        PhaseQuery::Hash(_) => 64,
    }
}

/// Turn an adaptive machine into a local transcript collector.
pub enum Monitor<P, L> {
    /// Ready for the next command.
    Ready(P, L),
    /// Awaiting the reply to one issued command.
    Pending(P, L, PhaseQuery),
    /// Invalid transition or failed allocation.
    Failed,
}

impl<P: PhaseMachine, L: PhaseLog> Collector<usize, Vec<u8>, L> for Monitor<P, L> {
    fn step(self) -> ReplayStep<Self, usize, L> {
        match self {
            Self::Ready(p, log) => match p.next() {
                None => ReplayStep::Done(log),
                Some((pending, query)) => {
                    let n = reply_width(&query);
                    ReplayStep::Need(Self::Pending(pending, log, query), n)
                }
            },
            _ => ReplayStep::Reject,
        }
    }

    fn resume(self, answer: Vec<u8>) -> Self {
        match self {
            Self::Pending(p, log, query) => {
                if answer.len() != reply_width(&query) {
                    return Self::Failed;
                }
                let next = p.resume(&answer);
                match log.record(query, answer) {
                    Some(updated) => Self::Ready(next, updated),
                    None => Self::Failed,
                }
            }
            _ => Self::Failed,
        }
    }
}

/// Decode one Goldilocks candidate without reducing rejected samples.
pub fn gold_word(reply: &[u8]) -> Option<u64> {
    if reply.len() != 8 {
        return None;
    }
    let value = u64::from_le_bytes([
        reply[0], reply[1], reply[2], reply[3], reply[4], reply[5], reply[6], reply[7],
    ]);
    if value < 18446744069414584321 {
        Some(value)
    } else {
        None
    }
}

/// Collection part of a field request, after the start and before the receipt.
/// The enclosing monitor retains all candidates, including rejected bytes.
pub struct GoldReads {
    message: Vec<u8>,
    offset: usize,
    remaining: usize,
    fuel: usize,
}

impl GoldReads {
    /// A suspended collection can resume at an existing stream offset.
    pub fn new(message: Vec<u8>, offset: usize, remaining: usize, fuel: usize) -> Option<Self> {
        if fuel > (usize::MAX - offset) / 8 {
            return None;
        }
        Some(Self {
            message,
            offset,
            remaining,
            fuel,
        })
    }
}

impl PhaseMachine for GoldReads {
    fn next(self) -> Option<(Self, PhaseQuery)> {
        if self.fuel == 0 || self.remaining == 0 {
            return None;
        }
        let query = PhaseQuery::Read(self.message.clone(), self.offset, 8);
        Some((self, query))
    }

    fn resume(mut self, answer: &[u8]) -> Self {
        if self.fuel != 0 && self.remaining != 0 && answer.len() == 8 {
            self.fuel -= 1;
            self.offset += 8;
            if gold_word(answer).is_some() {
                self.remaining -= 1;
            }
        }
        self
    }
}

/// Append the field start frame to the prepared transcript.
pub fn gold_pending(mut input: Vec<u8>, label: &[u8], count: usize) -> Vec<u8> {
    input = emit_block(input, &[4]);
    input = emit_block(input, &(label.len() as u64).to_le_bytes());
    input.extend_from_slice(label);
    input = emit_block(input, &24u64.to_le_bytes());
    input = emit_block(input, &18446744069414584321u128.to_le_bytes());
    emit_block(input, &(count as u64).to_le_bytes())
}

/// Oracle commands for a Goldilocks field vector, including its receipt.
/// A suspended request ends without issuing the receipt query.
pub enum GoldRequest {
    /// Start the reader for the framed request.
    Begin(GoldReads, Vec<u8>),
    /// Accumulate the raw trials in the receipt message.
    Collect(GoldReads, Vec<u8>),
    /// Read the digest after starting the receipt reader.
    Digest(Vec<u8>),
    /// The receipt has been read.
    Done,
}

impl GoldRequest {
    /// Count is in base-field words. The caller supplies the prepared transcript.
    pub fn new(input: Vec<u8>, label: &[u8], count: usize, fuel: usize) -> Option<Self> {
        if label.len() > usize::MAX - 41 || input.len() > usize::MAX - 41 - label.len() {
            return None;
        }
        if fuel > (usize::MAX - 34) / 8 {
            return None;
        }
        let pending = gold_pending(input, label, count);
        let receipt = emit_block(Vec::new(), b"HasteBoots consumed field bytes v1");
        let reads = GoldReads {
            message: pending,
            offset: 0,
            remaining: count,
            fuel,
        };
        Some(Self::Begin(reads, receipt))
    }
}

impl PhaseMachine for GoldRequest {
    fn next(self) -> Option<(Self, PhaseQuery)> {
        match self {
            Self::Begin(reads, receipt) => {
                let start = PhaseQuery::Start(reads.message.clone());
                Some((Self::Begin(reads, receipt), start))
            }
            Self::Collect(reads, receipt) => {
                if reads.remaining == 0 {
                    let start = PhaseQuery::Start(receipt.clone());
                    return Some((Self::Digest(receipt), start));
                }
                match reads.next() {
                    Some((pending, query)) => Some((Self::Collect(pending, receipt), query)),
                    None => None,
                }
            }
            Self::Digest(receipt) => Some((Self::Done, PhaseQuery::Read(receipt, 0, 64))),
            Self::Done => None,
        }
    }

    fn resume(self, answer: &[u8]) -> Self {
        match self {
            Self::Begin(reads, receipt) => Self::Collect(reads, receipt),
            Self::Collect(reads, mut receipt) => {
                receipt.extend_from_slice(answer);
                Self::Collect(reads.resume(answer), receipt)
            }
            state => state,
        }
    }
}

/// The scalar challenge has one extension element with four base-field words.
pub fn gold_scalar(
    input: Vec<u8>,
    descriptor: &[u8; 1158],
    label: &[u8],
    fuel: usize,
) -> Option<GoldRequest> {
    if input.len() > usize::MAX - 1158 {
        return None;
    }
    GoldRequest::new(emit_block(input, descriptor), label, 4, fuel)
}

/// Append the kind-5 receipt with the byte count of all attempted words.
pub fn gold_finish(mut input: Vec<u8>, label: &[u8], consumed: usize, digest: &[u8]) -> Vec<u8> {
    input = emit_block(input, &[5]);
    input = emit_block(input, &(label.len() as u64).to_le_bytes());
    input.extend_from_slice(label);
    input = emit_block(input, &80u64.to_le_bytes());
    input = emit_block(input, &(consumed as u128).to_le_bytes());
    input.extend_from_slice(digest);
    input
}

/// Updated transcript and four base-field coordinates in basis order.
pub struct ScalarValue {
    /// The transcript after absorbing the receipt.
    pub input: Vec<u8>,
    /// Accepted Goldilocks representatives.
    pub words: Vec<u64>,
}

/// State shared between trial reads and the final receipt.
pub struct ScalarState {
    reads: GoldReads,
    label: Vec<u8>,
    words: Vec<u64>,
}

/// Local value replay. The enclosing verifier checks the oracle answers.
pub enum ScalarReplay {
    /// Start the prepared field reader.
    Begin(ScalarState),
    /// Read the next word or start the receipt.
    Trial(ScalarState),
    /// Read the receipt digest.
    Digest(ScalarState),
    /// Completed scalar.
    Complete(ScalarValue),
    /// Incorrect reply width or transition.
    Invalid,
}

pub fn scalar_replay(
    input: Vec<u8>,
    descriptor: &[u8; 1158],
    label: Vec<u8>,
    fuel: usize,
) -> Option<ScalarReplay> {
    // Both frames carry the label. Their other bytes total 41 + 97.
    if label.len() > (usize::MAX - 1296) / 2 || input.len() > usize::MAX - 1296 - 2 * label.len() {
        return None;
    }
    if fuel > (usize::MAX - 34) / 8 {
        return None;
    }
    let message = gold_pending(emit_block(input, descriptor), &label, 4);
    let reads = GoldReads {
        message,
        offset: 0,
        remaining: 4,
        fuel,
    };
    Some(ScalarReplay::Begin(ScalarState {
        reads,
        label,
        words: Vec::with_capacity(4),
    }))
}

impl Collector<usize, Vec<u8>, Option<ScalarValue>> for ScalarReplay {
    fn step(self) -> ReplayStep<Self, usize, Option<ScalarValue>> {
        match self {
            Self::Begin(_) => ReplayStep::Need(self, 0),
            Self::Trial(ref s) => {
                if s.reads.remaining == 0 {
                    ReplayStep::Need(self, 0)
                } else if s.reads.fuel == 0 {
                    ReplayStep::Done(None)
                } else {
                    ReplayStep::Need(self, 8)
                }
            }
            Self::Digest(_) => ReplayStep::Need(self, 64),
            Self::Complete(value) => ReplayStep::Done(Some(value)),
            Self::Invalid => ReplayStep::Reject,
        }
    }

    // Aeneas models Vec::len directly, while Vec::is_empty is opaque.
    #[allow(clippy::len_zero)]
    fn resume(self, answer: Vec<u8>) -> Self {
        match self {
            Self::Begin(s) if answer.len() == 0 => Self::Trial(s),
            Self::Trial(mut s) => {
                if s.reads.remaining == 0 {
                    return if answer.len() == 0 {
                        Self::Digest(s)
                    } else {
                        Self::Invalid
                    };
                }
                if s.reads.fuel == 0 || answer.len() != 8 {
                    return Self::Invalid;
                }
                if let Some(x) = gold_word(&answer) {
                    s.words.push(x);
                }
                s.reads = s.reads.resume(&answer);
                Self::Trial(s)
            }
            Self::Digest(s) if answer.len() == 64 => {
                let input = gold_finish(s.reads.message, &s.label, s.reads.offset, &answer);
                Self::Complete(ScalarValue {
                    input,
                    words: s.words,
                })
            }
            _ => Self::Invalid,
        }
    }
}

/// Reconstructed row-fold transcript and coordinates in draw order.
pub type FoldValues = (Vec<u8>, Vec<Vec<u64>>);

/// Inputs shared by all scalar draws in a row fold.
pub struct FoldCursor<'a> {
    descriptor: &'a [u8; 1158],
    fuel: usize,
    remaining: usize,
    words: Vec<Vec<u64>>,
}

/// Value replay for WhirStageExecution.coefficients.
pub enum RowFolds<'a> {
    /// No draw has started.
    Start(FoldCursor<'a>, Vec<u8>),
    /// A draw is in progress.
    Active(FoldCursor<'a>, ScalarReplay),
    /// Invalid resume before requesting an answer.
    Invalid,
}

pub fn row_folds(
    descriptor: &[u8; 1158],
    input: Vec<u8>,
    count: usize,
    fuel: usize,
) -> Option<RowFolds<'_>> {
    // Each completed scalar appends 1296 fixed bytes and two 30-byte labels.
    if count > (usize::MAX - input.len()) / 1356 || fuel > (usize::MAX - 34) / 8 {
        return None;
    }
    let cursor = FoldCursor {
        descriptor,
        fuel,
        remaining: count,
        words: Vec::new(),
    };
    Some(RowFolds::Start(cursor, input))
}

fn begin_fold(
    mut cursor: FoldCursor<'_>,
    input: Vec<u8>,
) -> ReplayStep<RowFolds<'_>, usize, Option<FoldValues>> {
    if cursor.remaining == 0 {
        return ReplayStep::Done(Some((input, cursor.words)));
    }
    cursor.remaining -= 1;
    let label = emit_block(Vec::new(), b"LiftWHIR multi-root row fold r");
    match scalar_replay(input, cursor.descriptor, label, cursor.fuel) {
        Some(draw) => ReplayStep::Need(RowFolds::Active(cursor, draw), 0),
        None => ReplayStep::Reject,
    }
}

impl Collector<usize, Vec<u8>, Option<FoldValues>> for RowFolds<'_> {
    fn step(self) -> ReplayStep<Self, usize, Option<FoldValues>> {
        match self {
            Self::Start(cursor, input) => begin_fold(cursor, input),
            Self::Active(mut cursor, draw) => match draw.step() {
                ReplayStep::Need(pending, n) => ReplayStep::Need(Self::Active(cursor, pending), n),
                ReplayStep::Done(Some(value)) => {
                    cursor.words.push(value.words);
                    begin_fold(cursor, value.input)
                }
                ReplayStep::Done(None) => ReplayStep::Done(None),
                ReplayStep::Reject => ReplayStep::Reject,
            },
            Self::Invalid => ReplayStep::Reject,
        }
    }

    fn resume(self, answer: Vec<u8>) -> Self {
        match self {
            Self::Active(cursor, draw) => Self::Active(cursor, draw.resume(answer)),
            _ => Self::Invalid,
        }
    }
}

/// A continuation may use all previously accepted extension coordinates.
/// Return the extra transcript bytes and label for the next scalar.
pub trait DrawPlan: Sized {
    /// Return the next frame and label, or finish with all collected words.
    fn next(self, words: &[Vec<u64>]) -> Option<(Self, Vec<u8>, Vec<u8>)>;
}

pub struct ChainCursor<'a, P> {
    descriptor: &'a [u8; 1158],
    fuel: usize,
    plan: P,
    words: Vec<Vec<u64>>,
}

/// Scalar replay with transcript frames between draws.
pub enum ScalarChain<'a, P> {
    /// The next draw has yet to be selected.
    Start(ChainCursor<'a, P>, Vec<u8>),
    /// One scalar is in progress.
    Active(ChainCursor<'a, P>, ScalarReplay),
    /// A reply arrived without a pending draw.
    Invalid,
}

pub fn scalar_chain<P: DrawPlan>(
    descriptor: &[u8; 1158],
    input: Vec<u8>,
    fuel: usize,
    plan: P,
) -> ScalarChain<'_, P> {
    ScalarChain::Start(
        ChainCursor {
            descriptor,
            fuel,
            plan,
            words: Vec::new(),
        },
        input,
    )
}

fn begin_chain<P: DrawPlan>(
    cursor: ChainCursor<'_, P>,
    mut input: Vec<u8>,
) -> ReplayStep<ScalarChain<'_, P>, usize, Option<FoldValues>> {
    let (plan, extra, label) = match cursor.plan.next(&cursor.words) {
        None => return ReplayStep::Done(Some((input, cursor.words))),
        Some(request) => request,
    };
    if extra.len() > usize::MAX - input.len() {
        return ReplayStep::Reject;
    }
    input.extend_from_slice(&extra);
    match scalar_replay(input, cursor.descriptor, label, cursor.fuel) {
        Some(draw) => {
            ReplayStep::Need(ScalarChain::Active(ChainCursor { plan, ..cursor }, draw), 0)
        }
        None => ReplayStep::Reject,
    }
}

impl<P: DrawPlan> Collector<usize, Vec<u8>, Option<FoldValues>> for ScalarChain<'_, P> {
    fn step(self) -> ReplayStep<Self, usize, Option<FoldValues>> {
        match self {
            Self::Start(cursor, input) => begin_chain(cursor, input),
            Self::Active(mut cursor, draw) => match draw.step() {
                ReplayStep::Need(pending, n) => ReplayStep::Need(Self::Active(cursor, pending), n),
                ReplayStep::Done(Some(value)) => {
                    cursor.words.push(value.words);
                    begin_chain(cursor, value.input)
                }
                ReplayStep::Done(None) => ReplayStep::Done(None),
                ReplayStep::Reject => ReplayStep::Reject,
            },
            Self::Invalid => ReplayStep::Reject,
        }
    }

    fn resume(self, answer: Vec<u8>) -> Self {
        match self {
            Self::Active(cursor, draw) => Self::Active(cursor, draw.resume(answer)),
            _ => Self::Invalid,
        }
    }
}

/// Frames supplied by the stage reader, in their registered wire format.
pub enum StagePlan {
    /// Row frame, cross frame, middle, suffix and row-fold count.
    Gamma(Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, usize),
    /// Cross frame, middle, suffix and row-fold count.
    Beta(Vec<u8>, Vec<u8>, Vec<u8>, usize),
    /// Pending extra bytes, suffix and remaining row-fold count.
    Rows(Vec<u8>, Vec<u8>, usize),
    /// The second DEEP challenge remains.
    Second,
    /// All stage challenges have been collected.
    Done,
}

impl DrawPlan for StagePlan {
    fn next(self, _: &[Vec<u64>]) -> Option<(Self, Vec<u8>, Vec<u8>)> {
        match self {
            Self::Gamma(row, cross, middle, suffix, n) => Some((
                Self::Beta(cross, middle, suffix, n),
                row,
                emit_block(Vec::new(), b"WHIR deferred batch gamma v1"),
            )),
            Self::Beta(cross, middle, suffix, n) => Some((
                Self::Rows(middle, suffix, n),
                cross,
                emit_block(Vec::new(), b"LiftWHIR deferred stage beta v1"),
            )),
            Self::Rows(mut extra, suffix, n) => {
                if n == 0 {
                    extra.extend_from_slice(&suffix);
                    Some((
                        Self::Second,
                        extra,
                        emit_block(Vec::new(), b"LiftWHIR DEEP batch gamma"),
                    ))
                } else {
                    Some((
                        Self::Rows(Vec::new(), suffix, n - 1),
                        extra,
                        emit_block(Vec::new(), b"LiftWHIR multi-root row fold r"),
                    ))
                }
            }
            Self::Second => Some((
                Self::Done,
                Vec::new(),
                emit_block(Vec::new(), b"LiftWHIR DEEP batch gamma round 2"),
            )),
            Self::Done => None,
        }
    }
}

fn stage_frame<const N: usize>(label: &[u8; N], payload: &[u8]) -> Vec<u8> {
    let out = emit_block(Vec::new(), &[1]);
    let out = emit_block(out, &(N as u64).to_le_bytes());
    let out = emit_block(out, label);
    let mut out = emit_block(out, &(payload.len() as u64).to_le_bytes());
    out.extend_from_slice(payload);
    out
}

/// Frame canonical stage vector payloads in the registered transcript order.
/// The caller supplies nested vector headers and field encodings in each payload.
pub fn stage_plan(
    rows: &[u8],
    crosses: &[u8],
    middle: Vec<u8>,
    suffix: Vec<u8>,
    folds: usize,
) -> StagePlan {
    let row = stage_frame(b"LiftWHIR deferred row evals v1", rows);
    let cross = stage_frame(b"LiftWHIR deferred cross evals v1", crosses);
    StagePlan::Gamma(row, cross, middle, suffix, folds)
}

fn stage_length(out: Vec<u8>, n: u64) -> Vec<u8> {
    if n < 251 {
        emit_block(out, &[n as u8])
    } else if n < 65536 {
        let out = emit_block(out, &[251]);
        emit_block(out, &(n as u16).to_le_bytes())
    } else if n < 4294967296 {
        let out = emit_block(out, &[252]);
        emit_block(out, &(n as u32).to_le_bytes())
    } else {
        let out = emit_block(out, &[253]);
        emit_block(out, &n.to_le_bytes())
    }
}

/// Append a stage value in the registered vector format.
pub trait StageWrite {
    /// Return the original buffer extended by this value.
    fn write_stage(&self, out: Vec<u8>) -> Vec<u8>;
}

impl StageWrite for u64 {
    fn write_stage(&self, out: Vec<u8>) -> Vec<u8> {
        emit_block(out, &self.to_le_bytes())
    }
}

impl StageWrite for [u64; 4] {
    fn write_stage(&self, out: Vec<u8>) -> Vec<u8> {
        emit_words(emit_block(out, &[4]), self, 0, 4)
    }
}

impl<T: StageWrite> StageWrite for Vec<T> {
    fn write_stage(&self, out: Vec<u8>) -> Vec<u8> {
        let mut out = stage_length(out, self.len() as u64);
        let mut i = 0;
        while i < self.len() {
            out = self[i].write_stage(out);
            i += 1;
        }
        out
    }
}

/// Construct the challenge plan from the stage, table, query and cell axes and
/// the missing-table vectors of quartic evaluations.
pub fn typed_stage_plan(
    rows: &Vec<Vec<Vec<Vec<u64>>>>,
    crosses: &Vec<Vec<[u64; 4]>>,
    middle: Vec<u8>,
    suffix: Vec<u8>,
    folds: usize,
) -> StagePlan {
    let row = rows.write_stage(Vec::new());
    let cross = crosses.write_stage(Vec::new());
    stage_plan(&row, &cross, middle, suffix, folds)
}

// The native book has one stage, one table, one query, four lanes per
// physical row and no missing tables. Emit words directly into the frame.
fn native_stage<const N: usize, const H: usize>(
    words: &[u64; N],
    header: &[u8; H],
    folds: usize,
) -> StagePlan {
    let row = emit_block(Vec::new(), header);
    let row = emit_words(row, words, 0, N);
    let cross = emit_block(
        Vec::new(),
        b"\x01\x20\0\0\0\0\0\0\0LiftWHIR deferred cross evals v1\x01\0\0\0\0\0\0\0\0",
    );
    StagePlan::Gamma(row, cross, Vec::new(), Vec::new(), folds)
}

/// Native blind-rotation stage with 186 four-lane rows and a 5,958-byte payload.
pub fn rotation_stage(words: &[u64; 744]) -> StagePlan {
    native_stage(
        words,
        b"\x01\x1e\0\0\0\0\0\0\0LiftWHIR deferred row evals v1\x46\x17\0\0\0\0\0\0\x01\x01\x01\xfb\xe8\x02",
        186,
    )
}

/// Native key-switch stage with 25 four-lane rows and an 804-byte payload.
pub fn switching_stage(words: &[u64; 100]) -> StagePlan {
    native_stage(
        words,
        b"\x01\x1e\0\0\0\0\0\0\0LiftWHIR deferred row evals v1\x24\x03\0\0\0\0\0\0\x01\x01\x01\x64",
        25,
    )
}

// Normalize both representatives before adding. Comparing against p-b keeps
// the addition in range even when both raw inputs are near u64::MAX.
fn masked_word(x: u64, pad: u64) -> u64 {
    let a = x % 18446744069414584321;
    let b = pad % 18446744069414584321;
    let gap = 18446744069414584321 - b;
    if a >= gap { a - gap } else { a + b }
}

/// Negacyclic shifts for the registered PBS rows, in ciphertext mask order.
pub fn ledger_angles(pair: &[u64; 1458]) -> [usize; 728] {
    let mut angles = [0; 728];
    let mut i = 0;
    while i < 728 {
        let x = masked_word(pair[i], pair[729 + i]);
        angles[i] = rotation(x) as usize;
        i += 1;
    }
    angles
}

fn mask_lanes<const N: usize>(mut folded: [u64; N], pads: &[u64; N]) -> [u64; N] {
    let mut i = 0;
    while i < N {
        folded[i] = masked_word(folded[i], pads[i]);
        i += 1;
    }
    folded
}

/// Mask the four folded lanes of each rotation row with memory slots 29000..29744.
pub fn masked_rotation_stage(folded: [u64; 744], pads: &[u64; 744]) -> StagePlan {
    rotation_stage(&mask_lanes(folded, pads))
}

/// Mask the four folded lanes of each switching row with memory slots 30000..30100.
pub fn masked_switching_stage(folded: [u64; 100], pads: &[u64; 100]) -> StagePlan {
    switching_stage(&mask_lanes(folded, pads))
}

/// The blinded evaluation and 228 combined quartic tail coefficients.
pub struct VeilWords {
    otp: [u64; 4],
    tail: Vec<[u64; 4]>,
}

impl VeilWords {
    /// Coordinates must use the canonical representatives of the installed job.
    pub fn new(otp: [u64; 4], tail: Vec<[u64; 4]>) -> Option<Self> {
        if tail.len() != 228 {
            return None;
        }
        Some(Self { otp, tail })
    }

    /// Encode both frames in transcript order.
    pub fn suffix(&self) -> Vec<u8> {
        let otp = self.otp.write_stage(Vec::new());
        let tail = self.tail.write_stage(Vec::new());
        let mut out = stage_frame(b"LiftWHIR VEIL ZK blinded y_eval_otp v1", &otp);
        let end = stage_frame(b"LiftWHIR VEIL ZK combined tail v1", &tail);
        out.extend_from_slice(&end);
        out
    }
}

/// Compute the VEIL values from gamma, beta and all row challenges, in order.
pub trait VeilSource {
    /// Each draw contains four canonical coordinates.
    fn finish(&self, draws: &[Vec<u64>]) -> VeilWords;
}

/// Stage replay that computes its suffix after the last row draw.
pub struct VeilPlan<S> {
    stage: StagePlan,
    source: S,
}

impl<S: VeilSource> VeilPlan<S> {
    /// Start from a fresh stage without a precomputed suffix.
    pub fn new(stage: StagePlan, source: S) -> Option<Self> {
        match stage {
            StagePlan::Gamma(row, cross, middle, suffix, n) => {
                #[allow(clippy::len_zero)] // Vec::len has an extracted model.
                if suffix.len() != 0 {
                    return None;
                }
                Some(Self {
                    stage: StagePlan::Gamma(row, cross, middle, suffix, n),
                    source,
                })
            }
            _ => None,
        }
    }
}

impl<S: VeilSource> DrawPlan for VeilPlan<S> {
    fn next(self, words: &[Vec<u64>]) -> Option<(Self, Vec<u8>, Vec<u8>)> {
        let stage = match self.stage {
            StagePlan::Rows(extra, _, 0) => {
                StagePlan::Rows(extra, self.source.finish(words).suffix(), 0)
            }
            other => other,
        };
        match stage.next(words) {
            None => None,
            Some((stage, extra, label)) => Some((
                Self {
                    stage,
                    source: self.source,
                },
                extra,
                label,
            )),
        }
    }
}

/// Replace the histogram prefix with its auxiliary pads, leaving the
/// sampled multiplicity tail at its absolute positions.
pub fn histogram_init(row: &mut [u64; 32768], aux: &[u64; 32768], offset: usize, width: usize) {
    let mut i = 0;
    while i < width {
        row[i] = aux[offset + i];
        i += 1;
    }
}

/// Add one chunk of active, deduplicated table addresses. The owner
/// discards the whole row on the first out-of-range address.
pub fn histogram_batch(row: &mut [u64; 32768], width: usize, bins: &[u16]) -> bool {
    let mut i = 0;
    while i < bins.len() {
        let j = bins[i] as usize;
        if j >= width {
            return false;
        }
        row[j] = masked_word(row[j], 1);
        i += 1;
    }
    true
}

/// Total height of the three distinct rotation comparison tables.
pub fn rotation_width() -> usize {
    1534
}

/// Total height of the five distinct switching comparison tables.
pub fn switching_width() -> usize {
    255
}

#[inline]
fn table_bin(base: u16, height: u16, position: u16) -> Option<u16> {
    if position < height {
        Some(base + position)
    } else {
        None
    }
}

/// Map the first matching row within a rotation request to its shared bin.
#[inline]
pub fn rotation_bin(request: usize, position: u16) -> Option<u16> {
    if request >= 18 {
        return None;
    }
    let i = request % 9;
    if i < 4 {
        table_bin(0, 257, position)
    } else if i < 8 {
        table_bin(257, 256, position)
    } else {
        table_bin(513, 1021, position)
    }
}

/// Map the first matching row within a switching request to its shared bin.
#[inline]
pub fn switching_bin(request: usize, position: u16) -> Option<u16> {
    if request == 0 {
        table_bin(0, 32, position)
    } else if request < 6 {
        table_bin(32, 64, position)
    } else if request == 6 {
        table_bin(96, 64, position)
    } else if request < 12 {
        table_bin(160, 64, position)
    } else if request == 12 {
        table_bin(224, 31, position)
    } else {
        None
    }
}

/// One canonical rotation coefficient supplies nine comparison requests.
/// Each half uses the same nine tables in the same order.
#[inline]
pub fn rotation_address(x: u64, level: usize) -> Option<u16> {
    if level >= 9 {
        return None;
    }
    let position = if level < 4 {
        gadget_digit(x, 8, level) + if top_flag(x) { 256 } else { 0 }
    } else if level < 8 {
        gadget_digit(x, 8, level)
    } else {
        let high = gadget_digit(x, 8, 4)
            + gadget_digit(x, 8, 5)
            + gadget_digit(x, 8, 6)
            + gadget_digit(x, 8, 7);
        (if top_flag(x) { 1020u64 } else { 1019u64 }) - high
    };
    rotation_bin(level, position as u16)
}

/// The incoming borrow selects the low bit of every noninitial row.
#[inline]
pub fn switching_address(x: u64, level: usize) -> Option<u16> {
    if level >= 13 {
        return None;
    }
    let d = gadget_digit(x, 5, level);
    let position = if level == 0 {
        d
    } else {
        2 * d + if borrow(x, 1u64 << (5 * level)) { 1 } else { 0 }
    };
    switching_bin(level, position as u16)
}

/// Saved canonical words used by the registered lookup producer.
pub trait LookupTrace {
    fn delta(&self, round: usize, half: usize, column: usize) -> u64;
    fn mask(&self, column: usize) -> u64;
}

/// Each rotation word represents two copies. A single zero word covers
/// both copies of the 296 padded rounds, each containing 2048 words.
#[inline]
fn lookup_word<T: LookupTrace>(trace: &T, rotation: bool, i: usize) -> (u64, u64) {
    if !rotation {
        (trace.mask(i), 2)
    } else if i < 1_490_944 {
        (trace.delta(i / 2048, (i / 1024) % 2, i % 1024), 2)
    } else {
        (0, 1_212_416)
    }
}

/// Process every level while the coefficient is in a register.
#[inline]
fn lookup_block(rotation: bool, word: u64, weight: u64, row: &mut [u64; 32768]) -> bool {
    let stride = if rotation { 9 } else { 13 };
    let mut level = 0;
    while level < stride {
        let address = if rotation {
            rotation_address(word, level)
        } else {
            switching_address(word, level)
        };
        let Some(bin) = address else {
            return false;
        };
        let j = bin as usize;
        row[j] = masked_word(row[j], weight);
        level += 1;
    }
    true
}

/// Count 728 pairs of 1024-word halves and one padding word, or 1024 nonces.
#[inline]
pub fn lookup_histogram<T: LookupTrace>(trace: &T, rotation: bool, row: &mut [u64; 32768]) -> bool {
    let end = if rotation { 1_490_945 } else { 1024 };
    let mut i = 0;
    while i < end {
        let (word, weight) = lookup_word(trace, rotation, i);
        if !lookup_block(rotation, word, weight, row) {
            return false;
        }
        i += 1;
    }
    true
}

/// Gate frames use a fixed array of scalars, without a vector length.
fn gate_four(p: &[[u64; 4]; 4], out: Vec<u8>) -> Vec<u8> {
    let out = p[0].write_stage(out);
    let out = p[1].write_stage(out);
    let out = p[2].write_stage(out);
    p[3].write_stage(out)
}

pub fn gate_y_frame(y: &[u64; 4]) -> Vec<u8> {
    stage_frame(b"AuxZkBatch y_lin_gate v1", &y.write_stage(Vec::new()))
}

pub fn gate_poly_frame(i: u8, p: &[[u64; 4]; 4]) -> Option<Vec<u8>> {
    if i >= 11 {
        return None;
    }
    let payload = gate_four(p, emit_block(Vec::new(), &[i]));
    Some(stage_frame(b"AuxZkBatch gate sc poly v1", &payload))
}

pub fn gate_end_frame(sent: &[[u64; 4]; 4]) -> Vec<u8> {
    stage_frame(b"AuxZkBatch gate terminal v1", &gate_four(sent, Vec::new()))
}

/// Logical oracle responses of a bounded registered online comparison.
/// Each request starts from the same 42-byte slot and salt domain. At
/// most nine eight-byte words or one digest are read per request, so the
/// output fits in the first SHAKE256 rate block.
pub struct ReplyTape {
    pub bytes: Vec<u8>,
    pub commands: usize,
    pub starts: usize,
    pub absorbed: usize,
    pub blocks: usize,
}

impl ReplyTape {
    pub fn new(bytes: Vec<u8>) -> Self {
        Self {
            bytes,
            commands: 0,
            starts: 0,
            absorbed: 0,
            blocks: 0,
        }
    }

    pub fn request(&mut self, len: usize) {
        self.commands += 1;
        self.starts += 1;
        self.absorbed += len;
        self.blocks += 1 + (42 + len) / 136;
    }

    pub fn read<const N: usize>(&mut self, bytes: &[u8; N]) {
        self.commands += 1;
        self.bytes.extend_from_slice(bytes);
    }
}

/// Streaming operations in one fixed online oracle domain.
pub trait LiveXof<S> {
    fn open(&self, pending: &[u8], receipt_tag: &[u8; 34]) -> S;
    fn trial(&self, state: &mut S) -> [u8; 8];
    fn absorb(&self, state: &mut S, bytes: &[u8; 8]);
    fn digest(&self, state: S) -> [u8; 64];
}

/// The caller reserves the two frames and bounds fuel before entering.
/// Return the number of attempted words, including all rejections.
pub fn live_scalar<S, D: LiveXof<S>>(
    domain: &D,
    input: Vec<u8>,
    descriptor: &[u8; 1158],
    label: &[u8],
    fuel: usize,
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    let pending = gold_pending(emit_block(input, descriptor), label, 4);
    let mut state = domain.open(&pending, b"HasteBoots consumed field bytes v1");
    let mut words = [0; 4];
    let mut count = 0;
    let mut used = 0;
    while count < 4 {
        if used == fuel {
            return None;
        }
        let bytes = domain.trial(&mut state);
        domain.absorb(&mut state, &bytes);
        used += 1;
        if let Some(x) = gold_word(&bytes) {
            words[count] = x;
            count += 1;
        }
    }
    let digest = domain.digest(state);
    let post = gold_finish(pending, label, 8 * used, &digest);
    Some((post, words, used))
}

/// Draw the equality point after absorbing the initial gate claim.
fn gate_point<S, D: LiveXof<S>>(
    domain: &D,
    mut input: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
) -> Option<(Vec<u8>, [[u64; 4]; 11], usize)> {
    let mut point = [[0; 4]; 11];
    let mut trials = 0usize;
    let mut i = 0;
    while i < 11 {
        let Some((post, x, used)) = live_scalar(
            domain,
            input,
            descriptor,
            b"AuxZkBatch gate zerocheck r",
            fuel,
        ) else {
            return None;
        };
        if used > usize::MAX - trials {
            return None;
        }
        trials += used;
        point[i] = x;
        input = post;
        i += 1;
    }
    Some((input, point, trials))
}

pub struct GateSeeds {
    pub input: Vec<u8>,
    pub point: [[u64; 4]; 11],
    pub rho: [u64; 4],
    pub trials: usize,
}

/// Commit to y before sampling the equality point and masking scalar.
pub fn gate_seeds<S, D: LiveXof<S>>(
    domain: &D,
    mut input: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    y: &[u64; 4],
) -> Option<GateSeeds> {
    input.extend_from_slice(&gate_y_frame(y));
    let Some((input, point, trials)) = gate_point(domain, input, descriptor, fuel) else {
        return None;
    };
    let Some((input, rho, used)) = live_scalar(
        domain,
        input,
        descriptor,
        b"AuxZkBatch gate zerocheck rho",
        fuel,
    ) else {
        return None;
    };
    if used > usize::MAX - trials {
        return None;
    }
    if (rho[0] | rho[1] | rho[2] | rho[3]) == 0 {
        return None;
    }
    Some(GateSeeds {
        input,
        point,
        rho,
        trials: trials + used,
    })
}

/// Arithmetic behind a live gate sumcheck. The challenge is unavailable
/// until the corresponding polynomial has been committed to the transcript.
pub trait GateEngine {
    fn message(&self, i: usize, claim: body::Scalar) -> Option<[body::Scalar; 4]>;
    fn advance(&mut self, i: usize, p: &[body::Scalar; 4], z: body::Scalar)
    -> Option<body::Scalar>;
    fn terminal(&mut self, z: &[body::Scalar; 11]) -> Option<[body::Scalar; 4]>;
}

pub struct GateTrace {
    pub post: Vec<u8>,
    pub polys: [[body::Scalar; 4]; 11],
    pub z: [body::Scalar; 11],
    pub sent: [body::Scalar; 4],
    pub trials: usize,
}

pub fn gate_rounds<S, D: LiveXof<S>, E: GateEngine>(
    domain: &D,
    descriptor: &[u8; 1158],
    fuel: usize,
    engine: &mut E,
    mut input: Vec<u8>,
    mut claim: body::Scalar,
    mut trials: usize,
) -> Option<GateTrace> {
    let mut polys = [[[0; 4]; 4]; 11];
    let mut z = [[0; 4]; 11];
    let mut i = 0;
    while i < 11 {
        let Some(p) = engine.message(i, claim) else {
            return None;
        };
        let Some(frame) = gate_poly_frame(i as u8, &p) else {
            return None;
        };
        input.extend_from_slice(&frame);
        let Some((post, x, used)) =
            live_scalar(domain, input, descriptor, b"AuxZkBatch gate sc z", fuel)
        else {
            return None;
        };
        if used > usize::MAX - trials {
            return None;
        }
        trials += used;
        let Some(next) = engine.advance(i, &p, x) else {
            return None;
        };
        claim = next;
        polys[i] = p;
        z[i] = x;
        input = post;
        i += 1;
    }
    let Some(sent) = engine.terminal(&z) else {
        return None;
    };
    input.extend_from_slice(&gate_end_frame(&sent));
    Some(GateTrace {
        post: input,
        polys,
        z,
        sent,
        trials,
    })
}

/// Bind both multiplicity claims before sampling the ledger coefficient.
pub fn gate_linear<S, D: LiveXof<S>>(
    domain: &D,
    mut input: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    left: &[u64; 4],
    right: &[u64; 4],
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    let payload = right.write_stage(left.write_stage(Vec::new()));
    input.extend_from_slice(&stage_frame(
        b"HasteBoots AuxZkBatch mult tilde claims v1",
        &payload,
    ));
    live_scalar(domain, input, descriptor, b"AuxZkBatch gamma_lin v1", fuel)
}

/// Dynamic fields of the registered parent finish frame.
pub struct ForkFinish {
    /// Padded circuit size.
    pub padded: u64,
    /// Auxiliary memory cursor.
    pub cursor: u64,
    /// Multiplication gate count.
    pub gates: u64,
    /// Auxiliary commitment.
    pub aux: [u8; 64],
    /// Blind rotation commitment.
    pub rotation: [u8; 64],
    /// Key switching commitment.
    pub switching: [u8; 64],
    /// Gate C commitment.
    pub gate_c: [u8; 64],
}

fn fork_finish(mut prior: Vec<u8>, f: &ForkFinish) -> Vec<u8> {
    let out = stage_length(Vec::new(), f.padded);
    let out = stage_length(out, f.cursor);
    let out = stage_length(out, f.gates);
    let out = emit_block(out, &f.aux);
    let out = emit_block(out, &f.rotation);
    let out = emit_block(out, &f.switching);
    let out = emit_block(out, &f.gate_c);
    prior.extend_from_slice(&stage_frame(b"HasteBoots AuxZkBatch finish v1", &out));
    prior
}

pub trait ForkOracle {
    fn read64(&self, input: &[u8]) -> [u8; 64];
    fn start(&self, input: &[u8]);
}

pub struct ForkParts<const A: usize, const C: usize> {
    pub ask: [u8; A],
    pub reply: [u8; 37],
    pub checkpoint: [u8; 34],
    pub child: [u8; C],
    pub identity: [u8; 1182],
    pub receipt: [u8; 57],
}

pub type ForkFrames = ForkParts<112, 349>;

/// Fixed frames of a registered comparison branch, split around the
/// auxiliary and multiplicity roots and the child seed.
pub struct LookupFrames {
    pub upfront: [u8; 62],
    pub commitment: [u8; 56],
    pub counts: [u8; 49],
    pub fork: ForkParts<126, 363>,
}

fn lookup_parent(aux: &[u8; 64], mult: &[u8; 64], frames: &LookupFrames) -> Vec<u8> {
    let out = emit_block(Vec::new(), &frames.upfront);
    let out = emit_block(out, aux);
    let out = emit_block(out, &frames.commitment);
    let out = emit_block(out, mult);
    emit_block(out, &frames.counts)
}

pub fn lookup_child<D: ForkOracle>(
    domain: &D,
    aux: &[u8; 64],
    mult: &[u8; 64],
    frames: &LookupFrames,
) -> Vec<u8> {
    let parent = lookup_parent(aux, mult, frames);
    detached_child(domain, parent, &frames.fork)
}

/// Detached child of the registered classical parent. The gate verifier
/// needs only the child, but the checkpoint and zero-count field start
/// are observable in the shared oracle history.
pub fn fork_child<D: ForkOracle>(
    domain: &D,
    prior: Vec<u8>,
    finish: &ForkFinish,
    frames: &ForkFrames,
) -> Vec<u8> {
    let parent = fork_finish(prior, finish);
    detached_child(domain, parent, frames)
}

fn detached_child<D: ForkOracle, const A: usize, const C: usize>(
    domain: &D,
    parent: Vec<u8>,
    frames: &ForkParts<A, C>,
) -> Vec<u8> {
    let key = emit_block(parent, &frames.ask);
    let seed = domain.read64(&key);
    let answered = emit_block(emit_block(key, &frames.reply), &seed);
    let checkpoint = emit_block(answered, &frames.checkpoint);
    let _ = domain.read64(&checkpoint);
    let child = emit_block(emit_block(Vec::new(), &frames.child), &seed);
    let pending = emit_block(child, &frames.identity);
    domain.start(&pending);
    let digest = domain.read64(b"HasteBoots consumed field bytes v1");
    emit_block(emit_block(pending, &frames.receipt), &digest)
}

/// Draw the root coefficient only after the four terminal openings.
pub fn gate_fold<S, D: LiveXof<S>>(
    domain: &D,
    post: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    live_scalar(
        domain,
        post,
        descriptor,
        b"AuxZkBatch root fold gamma v1",
        fuel,
    )
}

/// The caller supplies the twelve off-diagonal entries in row order.
pub fn gate_beta<S, D: LiveXof<S>>(
    domain: &D,
    mut post: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    cross: &Vec<[u64; 4]>,
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    let payload = cross.write_stage(Vec::new());
    post.extend_from_slice(&stage_frame(b"AuxZkBatch cross evals v1", &payload));
    live_scalar(domain, post, descriptor, b"AuxZkBatch stage beta v1", fuel)
}

// At the installed profile each group is a singleton. The instance
// binds both vectors of roots, followed by slots, widths and claims.
fn instance_roots(out: Vec<u8>, f: &ForkFinish) -> Vec<u8> {
    let out = emit_block(out, &[4]);
    let out = emit_block(out, &f.aux);
    let out = emit_block(out, &f.rotation);
    let out = emit_block(out, &f.switching);
    emit_block(out, &f.gate_c)
}

fn instance_payload(f: &ForkFinish, claims: &[[u64; 4]; 4]) -> Vec<u8> {
    let out = emit_block(Vec::new(), &base_header().1);
    let out = instance_roots(out, f);
    let out = instance_roots(out, f);
    let out = emit_block(out, &[4, 0, 0, 0, 0]);
    let out = emit_block(out, &[4, 1, 1, 1, 1]);
    gate_four(claims, emit_block(out, &[4]))
}

/// Complete the registered instance and mask frames before sampling eta.
pub fn instance_eta<S, D: LiveXof<S>>(
    domain: &D,
    mut post: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    f: &ForkFinish,
    claims: &[[u64; 4]; 4],
    mask: &[u8; 64],
    value: &[u64; 4],
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    let payload = instance_payload(f, claims);
    post.extend_from_slice(&stage_frame(
        b"WHIR shared multi-root instance v2",
        &payload,
    ));
    let hidden = value.write_stage(emit_block(Vec::new(), mask));
    post.extend_from_slice(&stage_frame(b"WHIR shared ZK mask v1", &hidden));
    live_scalar(
        domain,
        post,
        descriptor,
        b"WHIR shared multi-root eta v1",
        fuel,
    )
}

/// Table compression for the two lookup challenges.
pub trait ShiftTest<G> {
    fn candidate(&self, y: [u64; 4], z: [u64; 4]) -> Option<G>;
}

/// Continue from the receipt of y, including receipts of rejected shifts.
pub fn live_shift<S, D: LiveXof<S>, G, T: ShiftTest<G>>(
    domain: &D,
    mut input: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    mut attempts: usize,
    table: &T,
    y: [u64; 4],
    mut spent: usize,
) -> Option<(Vec<u8>, [u64; 4], G, usize)> {
    while attempts > 0 {
        let Some((post, z, used)) = live_scalar(
            domain,
            input,
            descriptor,
            b"extension tuple reciprocal challenge",
            fuel,
        ) else {
            return None;
        };
        input = post;
        spent += used;
        if let Some(group) = table.candidate(y, z) {
            return Some((input, z, group, spent));
        }
        attempts -= 1;
    }
    None
}

/// Draw a table hash challenge once, then retry only the reciprocal shift.
pub fn live_table<S, D: LiveXof<S>, G, T: ShiftTest<G>>(
    domain: &D,
    input: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    attempts: usize,
    table: &T,
) -> Option<(Vec<u8>, [u64; 4], [u64; 4], G, usize)> {
    let Some((pre, y, first)) = live_scalar(
        domain,
        input,
        descriptor,
        b"extension tuple hash challenge",
        fuel,
    ) else {
        return None;
    };
    let Some((post, z, group, spent)) =
        live_shift(domain, pre, descriptor, fuel, attempts, table, y, first)
    else {
        return None;
    };
    Some((post, y, z, group, spent))
}

/// Draw one ordered registration branch. Each table starts at the preceding
/// receipt. The caller checks cumulative capacity and trial bounds.
pub fn live_tables<S, D: LiveXof<S>, G, T: ShiftTest<G>>(
    domain: &D,
    mut input: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    attempts: usize,
    tables: &[T],
) -> Option<(Vec<u8>, Vec<([u64; 4], [u64; 4])>, Vec<G>, usize)> {
    let mut pairs = Vec::with_capacity(tables.len());
    let mut groups = Vec::with_capacity(tables.len());
    let mut spent = 0;
    let mut i = 0;
    while i < tables.len() {
        let Some((post, y, z, group, used)) =
            live_table(domain, input, descriptor, fuel, attempts, &tables[i])
        else {
            return None;
        };
        input = post;
        spent += used;
        pairs.push((y, z));
        groups.push(group);
        i += 1;
    }
    Some((input, pairs, groups, spent))
}

impl StageWrite for [[u64; 4]; 4] {
    fn write_stage(&self, out: Vec<u8>) -> Vec<u8> {
        gate_four(self, out)
    }
}

/// The four registered vectors, indexed by request repetition.
pub struct LookupTop {
    /// Four masked evaluations per slot.
    pub evals: Vec<[[u64; 4]; 4]>,
    /// Masked rational sums used by the registered gate equations.
    pub sums: Vec<[u64; 4]>,
    /// Masked denominator products.
    pub dens: Vec<[u64; 4]>,
    /// Masked inverses of the products.
    pub invs: Vec<[u64; 4]>,
}

/// Append the complete top frame before the first layer request.
pub fn lookup_top(mut input: Vec<u8>, slots: usize, top: &LookupTop) -> Option<Vec<u8>> {
    if top.evals.len() != slots
        || top.sums.len() != slots
        || top.dens.len() != slots
        || top.invs.len() != slots
    {
        return None;
    }
    let out = top.evals.write_stage(Vec::new());
    let out = top.sums.write_stage(out);
    let out = top.dens.write_stage(out);
    let out = top.invs.write_stage(out);
    input.extend_from_slice(&stage_frame(b"LogUp-GKR hvzk top evals v1", &out));
    Some(input)
}

/// The input includes all layer frames, their receipts and the branch suffix.
pub fn live_delta<S, D: LiveXof<S>>(
    domain: &D,
    input: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    trials: usize,
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    let Some((post, delta, used)) = live_scalar(
        domain,
        input,
        descriptor,
        b"LogUp-GKR hvzk committed mult batch delta",
        fuel,
    ) else {
        return None;
    };
    Some((post, delta, trials + used))
}

/// Offset of the layer masks, immediately after the multiplicity blind.
pub fn gkr_masks(offset: usize) -> Vec<u8> {
    stage_frame(
        b"LogUp-GKR hvzk layer masks offset v1",
        &stage_length(Vec::new(), offset as u64),
    )
}

/// Depth is one-based, round is zero-based.
pub fn gkr_poly(depth: usize, round: usize, poly: &[[u64; 4]; 4]) -> Vec<u8> {
    let out = stage_length(Vec::new(), depth as u64);
    let out = stage_length(out, round as u64);
    stage_frame(b"LogUp-GKR sumcheck poly v1", &gate_four(poly, out))
}

/// The vector header carries the number of registered request slots.
pub fn gkr_children(depth: usize, children: &Vec<[[u64; 4]; 4]>) -> Vec<u8> {
    let out = stage_length(Vec::new(), depth as u64);
    stage_frame(b"LogUp-GKR hvzk child evals v1", &children.write_stage(out))
}

/// One native terminal row before applying the source mask.
pub struct TerminalSource {
    /// Four lanes of the unmasked evaluation.
    pub folded: [u64; 4],
    /// Four consecutive words from the terminal mask region.
    pub pads: [u64; 4],
}

impl StageWrite for TerminalSource {
    fn write_stage(&self, out: Vec<u8>) -> Vec<u8> {
        mask_lanes(self.folded, &self.pads).write_stage(out)
    }
}

/// Native terminal rows use four canonical words in registry order.
pub fn gkr_terminal(rows: &Vec<TerminalSource>) -> Vec<u8> {
    stage_frame(
        b"LogUp-GKR hvzk terminal sources v1",
        &rows.write_stage(Vec::new()),
    )
}

/// Pair each evaluation with four words from the checked terminal region.
pub fn terminal_rows(
    values: &Vec<[u64; 4]>,
    aux: &[u64; 32768],
    start: usize,
) -> Vec<TerminalSource> {
    let mut rows = Vec::with_capacity(values.len());
    let mut i = 0;
    while i < values.len() {
        let j = start + 4 * i;
        rows.push(TerminalSource {
            folded: values[i],
            pads: [aux[j], aux[j + 1], aux[j + 2], aux[j + 3]],
        });
        i += 1;
    }
    rows
}

/// A registered online GKR draw with its immediately preceding message.
pub enum GkrRequest {
    /// Initial fold, before the mask offset.
    First,
    /// The absolute mask offset.
    Mask(usize),
    /// Start the next layer.
    Alpha,
    /// Depth, round and cubic coefficients.
    Rho(usize, usize, [[u64; 4]; 4]),
    /// Depth and ordered child evaluations.
    Mu(usize, Vec<[[u64; 4]; 4]>),
}

fn gkr_scalar<S, D: LiveXof<S>>(
    domain: &D,
    mut input: Vec<u8>,
    descriptor: &[u8; 1158],
    request: GkrRequest,
    fuel: usize,
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    match request {
        GkrRequest::First => {
            live_scalar(domain, input, descriptor, b"LogUp-GKR layer fold mu", fuel)
        }
        GkrRequest::Mask(offset) => {
            input.extend_from_slice(&gkr_masks(offset));
            live_scalar(
                domain,
                input,
                descriptor,
                b"LogUp-GKR HyperPlonk ZK mask rho",
                fuel,
            )
        }
        GkrRequest::Alpha => live_scalar(
            domain,
            input,
            descriptor,
            b"LogUp-GKR layer batch alpha",
            fuel,
        ),
        GkrRequest::Rho(depth, round, p) => {
            input.extend_from_slice(&gkr_poly(depth, round, &p));
            live_scalar(domain, input, descriptor, b"LogUp-GKR sumcheck rho", fuel)
        }
        GkrRequest::Mu(depth, children) => {
            input.extend_from_slice(&gkr_children(depth, &children));
            live_scalar(domain, input, descriptor, b"LogUp-GKR layer fold mu", fuel)
        }
    }
}

/// Append the registered frame and charge every trial before returning the cursor.
pub fn gkr_draw<S, D: LiveXof<S>>(
    domain: &D,
    input: Vec<u8>,
    descriptor: &[u8; 1158],
    request: GkrRequest,
    fuel: usize,
    trials: usize,
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    let Some((post, x, used)) = gkr_scalar(domain, input, descriptor, request, fuel) else {
        return None;
    };
    if used > usize::MAX - trials {
        return None;
    }
    Some((post, x, trials + used))
}

/// Public rows in first-occurrence order for the native comparison tables.
/// The switching thresholds are radix-32 digits of the modulus minus one.
fn comparison_entry(rotation: bool, group: usize, j: u64) -> Vec<u64> {
    let mut row = Vec::with_capacity(3);
    if rotation {
        if group == 0 {
            if j < 256 {
                row.push(j);
                row.push(0);
            } else {
                row.push(0);
                row.push(1);
            }
        } else if group == 1 {
            row.push(j);
        } else {
            row.push(j + 1);
        }
    } else if group == 0 {
        row.push(j);
        row.push(if j > 0 { 1 } else { 0 });
    } else {
        let digit = j / 2;
        let incoming = j % 2;
        row.push(digit);
        row.push(incoming);
        if group < 4 {
            let limit = if group == 1 {
                0
            } else if group == 2 {
                28
            } else {
                31
            };
            row.push(if digit + incoming > limit { 1 } else { 0 });
        }
    }
    row
}

fn comparison_rows(rotation: bool, group: usize, height: usize) -> Vec<Vec<u64>> {
    let mut rows = Vec::with_capacity(height);
    let mut j = 0;
    while j < height {
        rows.push(comparison_entry(rotation, group, j as u64));
        j += 1;
    }
    rows
}

/// Only one copy of each distinct comparison table consumes challenges.
pub fn comparison_table(rotation: bool, group: usize) -> Option<(usize, Vec<Vec<u64>>)> {
    let (start, height) = if rotation {
        if group == 0 {
            (0, 257)
        } else if group == 1 {
            (257, 256)
        } else if group == 2 {
            (513, 1021)
        } else {
            return None;
        }
    } else if group == 0 {
        (0, 32)
    } else if group == 1 {
        (32, 64)
    } else if group == 2 {
        (96, 64)
    } else if group == 3 {
        (160, 64)
    } else if group == 4 {
        (224, 31)
    } else {
        return None;
    };
    Some((start, comparison_rows(rotation, group, height)))
}

/// A native leaf uses the very same bin as the multiplicity histogram.
/// Both halves of the full address space select this lower half.
#[inline]
pub fn fraction_bin<T: LookupTrace>(
    trace: &T,
    rotation: bool,
    slot: usize,
    i: usize,
) -> Option<u16> {
    if rotation {
        if slot >= 18 || i >= 1048576 {
            return None;
        }
        let x = if i < 745472 {
            trace.delta(i / 1024, slot / 9, i % 1024)
        } else {
            0
        };
        rotation_address(x, slot % 9)
    } else if i < 1024 {
        switching_address(trace.mask(i), slot)
    } else {
        None
    }
}

/// Read one denominator through the same checked address used by the histogram.
#[inline]
fn fraction_read<T: LookupTrace>(
    trace: &T,
    rotation: bool,
    slot: usize,
    i: usize,
    bins: &[[u64; 4]],
) -> Option<[u64; 4]> {
    let Some(bin) = fraction_bin(trace, rotation, slot, i) else {
        return None;
    };
    let j = bin as usize;
    if j >= bins.len() {
        return None;
    }
    Some(bins[j])
}

/// Adjacent denominators for one slot, with the repeated high coordinate
/// omitted. Each read is checked before advancing to the next address.
pub fn fraction_leaves<T: LookupTrace>(
    trace: &T,
    rotation: bool,
    slot: usize,
    depth: usize,
    bins: &[[u64; 4]],
) -> Option<Vec<([u64; 4], [u64; 4])>> {
    let limit = if rotation { 20 } else { 10 };
    if depth < 2 || depth > limit {
        return None;
    }
    let count = 1usize << (depth - 1);
    let mut leaves = Vec::with_capacity(count);
    let mut j = 0;
    while j < count {
        let Some(lo) = fraction_read(trace, rotation, slot, 2 * j, bins) else {
            break;
        };
        let Some(hi) = fraction_read(trace, rotation, slot, 2 * j + 1, bins) else {
            break;
        };
        leaves.push((lo, hi));
        j += 1;
    }
    if j == count { Some(leaves) } else { None }
}

/// The four standalone trees use WHB1 and the inner auxiliary context.
/// The last field is the zero round in little-endian order.
pub fn base_header() -> ([u8; 4], [u8; 64], [u8; 4]) {
    (
        *b"WHB1",
        [
            56, 28, 227, 58, 140, 116, 119, 175, 179, 90, 177, 164, 170, 148, 24, 11, 104, 27, 75,
            184, 68, 254, 91, 50, 100, 93, 246, 169, 151, 149, 202, 47, 136, 10, 27, 92, 229, 59,
            213, 230, 186, 103, 128, 240, 95, 100, 102, 165, 100, 202, 113, 127, 141, 0, 185, 45,
            134, 250, 210, 241, 212, 121, 107, 37,
        ],
        0u32.to_le_bytes(),
    )
}

/// Four consecutive canonical Goldilocks evaluations of a single base row.
#[inline]
pub fn base_leaf(i: u64, values: &[u64; 4]) -> [[u8; 8]; 6] {
    let (location, count) = leaf_words(i, 4);
    [
        location,
        count,
        values[0].to_le_bytes(),
        values[1].to_le_bytes(),
        values[2].to_le_bytes(),
        values[3].to_le_bytes(),
    ]
}

/// The private mask is a group of four base-field transforms. The
/// group frame omits the standalone round number.
#[inline]
pub fn mask_header() -> ([u8; 4], [u8; 64]) {
    (*b"WHG1", base_header().1)
}

/// Lane-major mask leaf, four coset evaluations per lane.
#[inline]
pub fn mask_leaf(i: u64, values: &[u64; 16]) -> [[u8; 8]; 18] {
    let (location, count) = leaf_words(i, 16);
    [
        location,
        count,
        values[0].to_le_bytes(),
        values[1].to_le_bytes(),
        values[2].to_le_bytes(),
        values[3].to_le_bytes(),
        values[4].to_le_bytes(),
        values[5].to_le_bytes(),
        values[6].to_le_bytes(),
        values[7].to_le_bytes(),
        values[8].to_le_bytes(),
        values[9].to_le_bytes(),
        values[10].to_le_bytes(),
        values[11].to_le_bytes(),
        values[12].to_le_bytes(),
        values[13].to_le_bytes(),
        values[14].to_le_bytes(),
        values[15].to_le_bytes(),
    ]
}

/// Run the same challenge plan as scalar_chain in the online domain.
/// Only reached with a fresh registered plan. Its 190 or 29 draws bound
/// both the transcript growth and the total number of nine-word trials.
fn live_chain<S, D: LiveXof<S>, P: DrawPlan>(
    domain: &D,
    mut input: Vec<u8>,
    descriptor: &[u8; 1158],
    mut plan: P,
) -> Option<FoldValues> {
    let mut words = Vec::new();
    loop {
        let Some((next, extra, label)) = plan.next(&words) else {
            return Some((input, words));
        };
        input.extend_from_slice(&extra);
        let Some((post, cell, _)) = live_scalar(domain, input, descriptor, &label, 9) else {
            return None;
        };
        let mut row = Vec::new();
        row.extend_from_slice(&cell);
        words.push(row);
        input = post;
        plan = next;
    }
}

fn stage_copy(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(bytes);
    out
}

/// Bind the masked terminal bank to the saved head through the top
/// frame. The VEIL suffix is determined by the draws of this run.
pub fn live_veil<S, D: LiveXof<S>, T: VeilSource>(
    domain: &D,
    input: Vec<u8>,
    descriptor: &[u8; 1158],
    stage: &StagePlan,
    source: T,
) -> Option<FoldValues> {
    let StagePlan::Gamma(row, cross, middle, suffix, k) = stage else {
        return None;
    };
    let fresh = StagePlan::Gamma(
        stage_copy(row),
        stage_copy(cross),
        stage_copy(middle),
        stage_copy(suffix),
        *k,
    );
    let Some(plan) = VeilPlan::new(fresh, source) else {
        return None;
    };
    live_chain(domain, input, descriptor, plan)
}

#[inline]
fn record_header(out: Vec<u8>, n: usize) -> Vec<u8> {
    let out = emit_block(out, b"\x01\x1c\0\0\0\0\0\0\0HasteBoots v13 lookup replay");
    emit_block(out, &(n as u64).to_le_bytes())
}

/// Emit the four roots and the two recorded phases directly into the
/// registered prefix. Only the stage tape can straddle a frame boundary.
pub fn append_record(
    prior: Vec<u8>,
    roots: &[[u8; 64]; 4],
    comparisons: &[u8],
    stages: &[u8],
) -> Option<Vec<u8>> {
    if prior.len() != 39437 || comparisons.len() > 47576 || stages.len() > 29784 {
        return None;
    }
    let base = 256 + comparisons.len();
    let total = base + stages.len();
    let n = if total > 65536 { 65536 } else { total };
    let (first, last) = stages.split_at(n - base);
    let mut out = emit_roots(record_header(prior, n), roots, 0, 4);
    out.extend_from_slice(comparisons);
    out.extend_from_slice(first);
    if !last.is_empty() {
        out = record_header(out, last.len());
        out.extend_from_slice(last);
    }
    Some(out)
}

/// Borrow the public entry installed by dispatch, with its online domain.
/// The registry and the service allowance stay unchanged.
pub fn installed<P, D>(
    slots: &[Option<(P, Salt, D)>],
    index: usize,
) -> Option<(u64, &(P, Salt, D))> {
    if index >= slots.len() {
        return None;
    }
    match &slots[index] {
        Some(entry) => Some((index as u64, entry)),
        None => None,
    }
}

/// Unfinalized SHAKE state. Restart always uses the same slot and salt.
pub trait PrefixState {
    fn reset_to(&mut self, domain: &Self);
    fn extend(&mut self, bytes: &[u8]);
}

/// A hash state and its exact input, private to one proof phase.
/// A saved state is never squeezed. Readers use independent snapshots.
pub struct PrefixCache<S> {
    pub saved: S,
    pub input: Vec<u8>,
    pub reused: usize,
    pub blocks: usize,
    pub compared: usize,
}

/// The saved length is usable only after comparing the entire prefix.
fn retained_prefix(old: &[u8], pending: &[u8]) -> usize {
    if old.len() > pending.len() {
        return 0;
    }
    if pending.split_at(old.len()).0 == old {
        old.len()
    } else {
        0
    }
}

/// Call after reserving room for pending. Counts refer to the 42-byte
/// online domain and exclude finalization, which still runs per request.
pub fn cache_request<S: PrefixState>(domain: &S, cache: &mut PrefixCache<S>, pending: &[u8]) {
    if cache.input.len() <= pending.len() {
        cache.compared += cache.input.len();
    }
    let kept = retained_prefix(&cache.input, pending);
    if kept == 0 {
        cache.saved.reset_to(domain);
        cache.input.resize(0, 0);
    }
    let suffix = pending.split_at(kept).1;
    cache.input.extend_from_slice(suffix);
    cache.saved.extend(suffix);
    cache.reused += kept;
    cache.blocks += (42 + kept) / 136;
}

/// Fixed sizes in the registered header. Keep the initial fourth root
/// on the replay tape and use the populated fourth root in the fork.
pub fn registered_finish(roots: &[[u8; 64]; 4], gate_c: [u8; 64]) -> ForkFinish {
    ForkFinish {
        padded: 15,
        cursor: 0,
        gates: 1745,
        aux: roots[0],
        rotation: roots[1],
        switching: roots[2],
        gate_c,
    }
}

/// Absorb a WHIR quadratic and draw the scalar for this variable.
/// The small round and variable ordinals each have one encoded byte.
pub fn quadratic_alpha<S, D: LiveXof<S>>(
    domain: &D,
    mut post: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    round: u8,
    variable: u8,
    poly: &[[u64; 4]; 3],
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    if round >= 4 || variable >= 3 {
        return None;
    }
    let data = emit_block(Vec::new(), &[round, variable]);
    let data = poly[0].write_stage(data);
    let data = poly[1].write_stage(data);
    let data = poly[2].write_stage(data);
    post.extend_from_slice(&stage_frame(b"WHIR sumcheck poly v1", &data));
    live_scalar(domain, post, descriptor, b"WHIR sumcheck alpha v1", fuel)
}

/// Header shared by all WHE1 leaves in the given WHIR round.
pub fn extension_header(round: u8) -> ([u8; 4], [u8; 64], [u8; 4]) {
    (*b"WHE1", base_header().1, [round, 0, 0, 0])
}

/// Each extension value in a WHE1 opening has a separate lane count.
#[inline]
pub fn extension_word(value: &[u64; 4]) -> [[u8; 8]; 5] {
    [
        4u64.to_le_bytes(),
        value[0].to_le_bytes(),
        value[1].to_le_bytes(),
        value[2].to_le_bytes(),
        value[3].to_le_bytes(),
    ]
}

/// Use the same one-based destination round as the extension header.
pub fn whir_point<S, D: LiveXof<S>>(
    domain: &D,
    mut post: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
    destination: u8,
    root: &[u8; 64],
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    if destination == 0 || destination > 3 {
        return None;
    }
    let data = emit_block(emit_block(Vec::new(), &[destination]), root);
    post.extend_from_slice(&stage_frame(b"WHIR round root v1", &data));
    live_scalar(domain, post, descriptor, b"WHIR ood point v1", fuel)
}

/// Bind the scalar evaluation before starting the query proof of work.
pub fn whir_evaluation(mut post: Vec<u8>, destination: u8, value: &[u64; 4]) -> Vec<u8> {
    let data = value.write_stage(emit_block(Vec::new(), &[destination]));
    post.extend_from_slice(&stage_frame(b"WHIR ood eval v1", &data));
    post
}

/// Fixed-size output of a framed challenge in the current online domain.
pub trait ChallengeOracle {
    fn bytes<const N: usize>(&self, input: &[u8]) -> [u8; N];
}

/// Transcript absorb for a known-size field. Keep the previous requests
/// in the same buffer so the new question extends its history.
fn whir_absorb<const L: usize, const N: usize>(
    post: Vec<u8>,
    kind: u8,
    label: &[u8; L],
    data: &[u8; N],
) -> Vec<u8> {
    let post = emit_block(post, &[kind]);
    let post = emit_block(post, &(L as u64).to_le_bytes());
    let post = emit_block(post, label);
    let post = emit_block(post, &(N as u64).to_le_bytes());
    emit_block(post, data)
}

fn whir_bytes<D: ChallengeOracle, const L: usize, const N: usize>(
    domain: &D,
    post: Vec<u8>,
    label: &[u8; L],
) -> (Vec<u8>, [u8; N]) {
    let pending = whir_absorb(post, 2, label, &(N as u64).to_le_bytes());
    let bytes = domain.bytes::<N>(&pending);
    (whir_absorb(pending, 3, label, &bytes), bytes)
}

pub fn whir_seed<D: ChallengeOracle>(domain: &D, post: Vec<u8>) -> (Vec<u8>, [u8; 32]) {
    whir_bytes(domain, post, b"WHIR PoW seed v1")
}

// One stack block, no per-trial allocation. The 11-byte prefix, 32 seed
// bytes and eight little-endian nonce bytes have no intervening lengths.
#[inline]
fn pow_frame(seed: &[u8; 32], id: u64) -> [u8; 51] {
    let n = id.to_le_bytes();
    [
        b'W', b'H', b'I', b'R', b'-', b'P', b'O', b'W', b'-', b'v', b'2', seed[0], seed[1],
        seed[2], seed[3], seed[4], seed[5], seed[6], seed[7], seed[8], seed[9], seed[10], seed[11],
        seed[12], seed[13], seed[14], seed[15], seed[16], seed[17], seed[18], seed[19], seed[20],
        seed[21], seed[22], seed[23], seed[24], seed[25], seed[26], seed[27], seed[28], seed[29],
        seed[30], seed[31], n[0], n[1], n[2], n[3], n[4], n[5], n[6], n[7],
    ]
}

#[inline]
pub fn pow_valid<D: ForkOracle>(domain: &D, seed: &[u8; 32], id: u64) -> bool {
    let digest = domain.read64(&pow_frame(seed, id));
    digest[0] == 0 && digest[1] == 0 && digest[2] < 64
}

/// Stop at the first passing nonce. A verifier makes just one test.
pub fn whir_mine<D: ForkOracle>(domain: &D, seed: &[u8; 32], limit: u64) -> Option<u64> {
    let mut id = 0;
    while id < limit {
        if pow_valid(domain, seed, id) {
            return Some(id);
        }
        id += 1;
    }
    None
}

/// Append the standard variable-width nonce before sampling any positions.
pub fn whir_queries<D: ChallengeOracle, const N: usize>(
    domain: &D,
    mut post: Vec<u8>,
    nonce: u64,
) -> (Vec<u8>, [u8; N]) {
    let encoded = stage_length(Vec::new(), nonce);
    post.extend_from_slice(&stage_frame(b"WHIR PoW nonce v1", &encoded));
    whir_bytes(domain, post, b"WHIR coset queries v1")
}

/// Keep repeated indices in draw order for the algebraic shift. Deduplication
/// only applies to the Merkle opening.
pub fn whir_positions<const N: usize, const T: usize>(
    bytes: &[u8; N],
    mask: u64,
) -> Option<[usize; T]> {
    if N != 8 * T {
        return None;
    }
    let mut result = [0; T];
    let mut i = 0;
    while i < T {
        let j = 8 * i;
        let word = u64::from_le_bytes([
            bytes[j],
            bytes[j + 1],
            bytes[j + 2],
            bytes[j + 3],
            bytes[j + 4],
            bytes[j + 5],
            bytes[j + 6],
            bytes[j + 7],
        ]);
        result[i] = (word & mask) as usize;
        i += 1;
    }
    Some(result)
}

pub fn whir_gamma<S, D: LiveXof<S>>(
    domain: &D,
    post: Vec<u8>,
    descriptor: &[u8; 1158],
    fuel: usize,
) -> Option<(Vec<u8>, [u64; 4], usize)> {
    live_scalar(domain, post, descriptor, b"WHIR shift gamma v1", fuel)
}

/// Bind the 64 final coefficients with the bincode sequence length.
/// They are the folded cells themselves, in increasing index order.
pub fn whir_final(mut post: Vec<u8>, coefficients: &[[u64; 4]; 64]) -> Vec<u8> {
    let mut data = stage_length(Vec::new(), 64);
    let mut i = 0;
    while i < 64 {
        data = coefficients[i].write_stage(data);
        i += 1;
    }
    post.extend_from_slice(&stage_frame(b"WHIR final poly v1", &data));
    post
}

/// Maintain a strictly increasing list. At most 106 draws are inserted.
/// Carry the displaced element to the right without allocating another list.
fn whir_insert(mut values: Vec<usize>, mut x: usize) -> Vec<usize> {
    let mut i = 0;
    while i < values.len() {
        let y = values[i];
        if x == y {
            return values;
        }
        if x < y {
            values[i] = x;
            x = y;
        }
        i += 1;
    }
    values.push(x);
    values
}

/// Canonical leaf order for an opening. Algebraic checks retain the original
/// ordered draws including all repetitions.
pub fn whir_unique<const T: usize>(ordered: &[usize; T]) -> Vec<usize> {
    let mut values = Vec::new();
    let mut i = 0;
    while i < T {
        values = whir_insert(values, ordered[i]);
        i += 1;
    }
    values
}

/// One level of a compact multiproof. Adjacent requested children use one
/// parent and need no sibling from the proof.
pub fn whir_layer(indices: &Vec<usize>) -> (Vec<usize>, Vec<usize>) {
    let mut parents = Vec::new();
    let mut missing = Vec::new();
    let mut i = 0;
    while i < indices.len() {
        let x = indices[i];
        i += 1;
        parents.push(x / 2);
        if x % 2 != 0 {
            missing.push(x - 1);
        } else if i < indices.len() && indices[i] == x + 1 {
            i += 1;
        } else {
            missing.push(x + 1);
        }
    }
    (parents, missing)
}

/// Compute once for all trees that share an opening list.
pub fn whir_path(mut indices: Vec<usize>, depth: usize) -> Vec<Vec<usize>> {
    let mut path = Vec::new();
    let mut i = 0;
    while i < depth {
        let (next, missing) = whir_layer(&indices);
        path.push(missing);
        indices = next;
        i += 1;
    }
    path
}

/// Read an ordered slice of a retained codeword or a tree layer.
pub fn whir_gather<T: Copy>(data: &Vec<T>, indices: &Vec<usize>, mut out: Vec<T>) -> Vec<T> {
    let mut i = 0;
    while i < indices.len() {
        out.push(data[indices[i]]);
        i += 1;
    }
    out
}

/// Read the compact multiproof in bottom-up layer order.
pub fn whir_nodes(layers: &Vec<Vec<body::Hash>>, path: &Vec<Vec<usize>>) -> Vec<body::Hash> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < path.len() {
        out = whir_gather(&layers[i], &path[i], out);
        i += 1;
    }
    out
}

/// Physical WHIR messages use the same fields at all three shifted stages.
pub fn whir_stage<const N: usize>(
    checks: [body::Polynomial; N],
    next_root: body::Hash,
    ood: body::Scalar,
    nonce: u64,
) -> body::Stage<N> {
    body::Stage {
        checks,
        next_root,
        ood,
        nonce,
    }
}

/// Close the fixed-profile proof. Every generated limb has the canonical
/// spelling, so all sixteen alternate-representation bits are clear.
#[allow(clippy::too_many_arguments)]
pub fn whir_fields(
    prefix: Vec<u8>,
    gates: body::Gate,
    cross: [body::Scalar; 12],
    groups: [body::Descriptor; 4],
    root: body::Hash,
    mask: body::Scalar,
    initial: body::Stage<2>,
    second: body::Stage<3>,
    third: body::Stage<3>,
    terminal: body::Polynomial,
    first_path: body::Base,
    second_path: body::Opening<8>,
    third_path: body::Opening<8>,
    poly: [body::Scalar; 64],
    nonce: u64,
    opening: body::Opening<2>,
) -> body::Fields {
    let last = body::Final {
        poly,
        nonce,
        opening,
    };
    let proof = body::Proof {
        initial,
        second,
        third,
        terminal,
        first_path,
        second_path,
        third_path,
        last,
    };
    let body = body::Body {
        gates,
        cross,
        groups,
        flags: 0,
        root,
        mask,
        proof,
    };
    body::Fields { prefix, body }
}

/// Pair the queried siblings before issuing any hash command for this level.
/// Positions are strictly increasing and below 2^depth, with depth at most 32.
fn whir_group(
    level: &Vec<(usize, body::Hash)>,
    path: &Vec<body::Hash>,
    mut read: usize,
) -> Option<(Vec<(usize, (body::Hash, body::Hash))>, usize)> {
    let mut pairs = Vec::new();
    let mut i = 0;
    while i < level.len() {
        let (x, digest) = level[i];
        i += 1;
        if x % 2 != 0 {
            if read >= path.len() {
                return None;
            }
            pairs.push((x / 2, (path[read], digest)));
            read += 1;
        } else if i < level.len() && level[i].0 == x + 1 {
            pairs.push((x / 2, (digest, level[i].1)));
            i += 1;
        } else {
            if read >= path.len() {
                return None;
            }
            pairs.push((x / 2, (digest, path[read])));
            read += 1;
        }
    }
    Some((pairs, read))
}

fn whir_parent<D: ForkOracle>(
    domain: &D,
    height: u8,
    index: usize,
    children: &(body::Hash, body::Hash),
) -> body::Hash {
    merkle::join(domain, height, index as u32, &children.0, &children.1)
}

fn whir_hash_level<D: ForkOracle>(
    domain: &D,
    height: u8,
    pairs: &Vec<(usize, (body::Hash, body::Hash))>,
) -> Vec<(usize, body::Hash)> {
    let mut next = Vec::new();
    let mut i = 0;
    while i < pairs.len() {
        let j = pairs[i].0;
        let hash = whir_parent(domain, height, j, &pairs[i].1);
        next.push((j, hash));
        i += 1;
    }
    next
}

/// Consume every sibling exactly once. A malformed level fails before
/// hashing any parent in that level. Leaf order comes from whir_unique.
pub fn whir_tree<D: ForkOracle>(
    domain: &D,
    root: &body::Hash,
    depth: usize,
    mut leaves: Vec<(usize, body::Hash)>,
    path: &Vec<body::Hash>,
) -> bool {
    let mut read = 0;
    let mut height = 0;
    while height < depth {
        let (pairs, used) = match whir_group(&leaves, path, read) {
            None => return false,
            Some(p) => p,
        };
        read = used;
        height += 1;
        leaves = whir_hash_level(domain, height as u8, &pairs);
    }
    read == path.len() && leaves.len() == 1 && leaves[0].0 == 0 && replay_matches(root, leaves[0].1)
}

/// The branch format is selected by the verifier's statically typed
/// opening. The location always comes from the transcript.
pub trait WhirLeaf {
    fn frame(&self, round: u8, index: u64) -> Vec<u8>;
}

impl<const N: usize> WhirLeaf for [u64; N] {
    fn frame(&self, _: u8, index: u64) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(212);
        if N == 4 {
            let (tag, ctx, round) = base_header();
            bytes = emit_block(bytes, &tag);
            bytes = emit_block(bytes, &ctx);
            bytes = emit_block(bytes, &round);
        } else {
            let (tag, ctx) = mask_header();
            bytes = emit_block(bytes, &tag);
            bytes = emit_block(bytes, &ctx);
        }
        let (pos, len) = leaf_words(index, N as u64);
        bytes = emit_block(bytes, &pos);
        bytes = emit_block(bytes, &len);
        emit_words(bytes, self, 0, N)
    }
}

impl<const N: usize> WhirLeaf for [[u64; 4]; N] {
    fn frame(&self, round: u8, index: u64) -> Vec<u8> {
        let (tag, ctx, id) = extension_header(round);
        let mut bytes = Vec::with_capacity(408);
        bytes = emit_block(bytes, &tag);
        bytes = emit_block(bytes, &ctx);
        bytes = emit_block(bytes, &id);
        let (pos, len) = leaf_words(index, N as u64);
        bytes = emit_block(bytes, &pos);
        bytes = emit_block(bytes, &len);
        let mut i = 0;
        while i < N {
            bytes = emit_block(bytes, &4u64.to_le_bytes());
            bytes = emit_words(bytes, &self[i], 0, 4);
            i += 1;
        }
        bytes
    }
}

// One hash per distinct position. Call after checking the block count.
fn whir_leaves<D: ForkOracle, T: WhirLeaf>(
    domain: &D,
    round: u8,
    unique: &Vec<usize>,
    blocks: &Vec<T>,
) -> Vec<(usize, body::Hash)> {
    let mut leaves = Vec::with_capacity(unique.len());
    let mut i = 0;
    while i < unique.len() {
        let index = unique[i];
        let msg = blocks[i].frame(round, index as u64);
        leaves.push((index, domain.read64(&msg)));
        i += 1;
    }
    leaves
}

/// Only use with the sorted distinct positions derived from the live
/// query bytes. The verifier fixes the height and round for each tree.
pub fn whir_authenticate<D: ForkOracle, T: WhirLeaf>(
    domain: &D,
    root: &body::Hash,
    depth: usize,
    round: u8,
    unique: &Vec<usize>,
    blocks: &Vec<T>,
    path: &Vec<body::Hash>,
) -> bool {
    if blocks.len() != unique.len() {
        return false;
    }
    let leaves = whir_leaves(domain, round, unique, blocks);
    whir_tree(domain, root, depth, leaves, path)
}

/// The registered wire has four singleton rows followed by the WHG1 mask.
pub fn whir_base<D: ForkOracle>(
    domain: &D,
    roots: &[[u8; 64]; 4],
    mask: &body::Hash,
    unique: &Vec<usize>,
    opening: &body::Base,
) -> bool {
    if opening.paths.len() != 4
        || opening.rows[0].len() != unique.len()
        || opening.rows[1].len() != unique.len()
        || opening.rows[2].len() != unique.len()
        || opening.rows[3].len() != unique.len()
    {
        return false;
    }
    let mut r = 0;
    while r < 4 {
        let leaves = whir_leaves(domain, 0, unique, &opening.rows[r]);
        if !whir_tree(domain, &roots[r], 15, leaves, &opening.paths[r]) {
            return false;
        }
        r += 1;
    }
    whir_authenticate(
        domain,
        mask,
        15,
        0,
        unique,
        &opening.masks,
        &opening.mask_path,
    )
}

/// The verifier tests the submitted nonce once. The prover's search cap
/// does not restrict the wire nonce. A bad nonce must stop before the draw.
pub fn whir_draw<D: ChallengeOracle + ForkOracle, const N: usize, const T: usize>(
    domain: &D,
    post: Vec<u8>,
    nonce: u64,
    mask: u64,
) -> Option<(Vec<u8>, [usize; T])> {
    let (post, seed) = whir_seed(domain, post);
    if !pow_valid(domain, &seed, nonce) {
        return None;
    }
    let (post, bytes) = whir_queries::<D, N>(domain, post, nonce);
    let Some(ordered) = whir_positions(&bytes, mask) else {
        return None;
    };
    Some((post, ordered))
}

/// Verifier transcript, field challenges and all sampled positions.
/// Repeated indices matter in the shift even when a leaf is opened once.
pub struct WhirReply<const T: usize> {
    pub post: Vec<u8>,
    pub point: body::Scalar,
    pub ordered: [usize; T],
    pub gamma: body::Scalar,
    pub trials: usize,
}

/// Run a registered shift exchange after the quadratic messages.
pub fn whir_exchange<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    const K: usize,
    const N: usize,
    const T: usize,
>(
    domain: &D,
    post: Vec<u8>,
    descriptor: &[u8; 1158],
    destination: u8,
    stage: &body::Stage<K>,
    mask: u64,
) -> Option<WhirReply<T>> {
    let Some((post, point, used)) =
        whir_point(domain, post, descriptor, 9, destination, &stage.next_root)
    else {
        return None;
    };
    let post = whir_evaluation(post, destination, &stage.ood);
    let Some((post, ordered)) = whir_draw::<D, N, T>(domain, post, stage.nonce, mask) else {
        return None;
    };
    let Some((post, gamma, extra)) = whir_gamma(domain, post, descriptor, 9) else {
        return None;
    };
    Some(WhirReply {
        post,
        point,
        ordered,
        gamma,
        trials: used + extra,
    })
}

/// The registered verifier instantiates these three operations with the
/// same four-lane arithmetic used by the prover. Each result is canonical.
pub trait WhirField {
    fn add(&self, a: body::Scalar, b: body::Scalar) -> body::Scalar;
    fn sub(&self, a: body::Scalar, b: body::Scalar) -> body::Scalar;
    fn mac(&self, a: body::Scalar, b: body::Scalar, c: body::Scalar) -> body::Scalar;
}

fn whir_same(x: body::Scalar, y: body::Scalar) -> bool {
    x[0] == y[0] && x[1] == y[1] && x[2] == y[2] && x[3] == y[3]
}

fn whir_endpoints<M: WhirField>(math: &M, poly: &body::Polynomial, claim: body::Scalar) -> bool {
    let sum = math.add(math.add(math.add(poly[0], poly[0]), poly[1]), poly[2]);
    whir_same(sum, claim)
}

fn whir_horner<M: WhirField>(
    math: &M,
    poly: &body::Polynomial,
    alpha: body::Scalar,
) -> body::Scalar {
    math.mac(alpha, math.mac(alpha, poly[2], poly[1]), poly[0])
}

/// Last claim and transcript after one stage of 1–3 quadratic messages.
pub struct WhirChecks<const K: usize> {
    pub post: Vec<u8>,
    pub claim: body::Scalar,
    pub alphas: [body::Scalar; K],
    pub trials: usize,
}

/// Check the endpoint sum before drawing each challenge. Absorb the
/// submitted limbs unchanged, including noncanonical representatives.
pub fn whir_checks<S, D: LiveXof<S>, M: WhirField, const K: usize>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    round: u8,
    checks: &[body::Polynomial; K],
    mut post: Vec<u8>,
    mut claim: body::Scalar,
) -> Option<WhirChecks<K>> {
    if K > 3 {
        return None;
    }
    let mut alphas = [[0; 4]; K];
    let mut trials = 0;
    let mut i = 0;
    loop {
        if i >= K {
            return Some(WhirChecks {
                post,
                claim,
                alphas,
                trials,
            });
        }
        let p = &checks[i];
        if !whir_endpoints(math, p, claim) {
            return None;
        }
        let Some((next, alpha, used)) =
            quadratic_alpha(domain, post, descriptor, 9, round, i as u8, p)
        else {
            return None;
        };
        post = next;
        trials += used;
        alphas[i] = alpha;
        claim = whir_horner(math, p, alpha);
        i += 1;
    }
}

/// Per-round verifier state. The ordered positions are kept for the shift.
/// Only the Merkle opening is indexed by the sorted distinct positions.
pub struct WhirRound<const K: usize, const T: usize> {
    pub reply: WhirReply<T>,
    pub alphas: [body::Scalar; K],
    pub claim: body::Scalar,
    pub check_trials: usize,
    pub unique: Vec<usize>,
}

fn whir_phase<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField,
    const K: usize,
    const N: usize,
    const T: usize,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    round: u8,
    stage: &body::Stage<K>,
    post: Vec<u8>,
    claim: body::Scalar,
    mask: u64,
) -> Option<WhirRound<K, T>> {
    if round >= 3 {
        return None;
    }
    let Some(verified) = whir_checks(domain, math, descriptor, round, &stage.checks, post, claim)
    else {
        return None;
    };
    let Some(reply) =
        whir_exchange::<S, D, K, N, T>(domain, verified.post, descriptor, round + 1, stage, mask)
    else {
        return None;
    };
    let unique = whir_unique(&reply.ordered);
    Some(WhirRound {
        reply,
        alphas: verified.alphas,
        claim: verified.claim,
        check_trials: verified.trials,
        unique,
    })
}

/// Verify the first shift, including all four base rows and the mask.
pub fn whir_first<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField,
    const N: usize,
    const T: usize,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    stage: &body::Stage<2>,
    post: Vec<u8>,
    claim: body::Scalar,
    roots: &[[u8; 64]; 4],
    mask_root: &body::Hash,
    opening: &body::Base,
) -> Option<WhirRound<2, T>> {
    let Some(out) =
        whir_phase::<S, D, M, 2, N, T>(domain, math, descriptor, 0, stage, post, claim, 32767)
    else {
        return None;
    };
    if !whir_base(domain, roots, mask_root, &out.unique, opening) {
        return None;
    }
    Some(out)
}

/// Verify an intermediate shift against the preceding commitment.
pub fn whir_later<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField,
    const N: usize,
    const T: usize,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    round: u8,
    stage: &body::Stage<3>,
    post: Vec<u8>,
    claim: body::Scalar,
    mask: u64,
    root: &body::Hash,
    depth: usize,
    opening: &body::Opening<8>,
) -> Option<WhirRound<3, T>> {
    let Some(out) =
        whir_phase::<S, D, M, 3, N, T>(domain, math, descriptor, round, stage, post, claim, mask)
    else {
        return None;
    };
    if !whir_authenticate(
        domain,
        root,
        depth,
        round,
        &out.unique,
        &opening.blocks,
        &opening.path,
    ) {
        return None;
    }
    Some(out)
}

/// Bind the terminal polynomial before testing its nonce. The final point
/// comparisons visit each authenticated position once, in opening order.
pub fn whir_open_last<D: ChallengeOracle + ForkOracle>(
    domain: &D,
    post: Vec<u8>,
    root: &body::Hash,
    proof: &body::Final,
) -> Option<Vec<usize>> {
    let committed = whir_final(post, &proof.poly);
    let Some((_, ordered)) = whir_draw::<D, 272, 34>(domain, committed, proof.nonce, 8191) else {
        return None;
    };
    let ids = whir_unique(&ordered);
    if !whir_authenticate(
        domain,
        root,
        13,
        3,
        &ids,
        &proof.opening.blocks,
        &proof.opening.path,
    ) {
        return None;
    }
    Some(ids)
}

/// Base field operations for public domain points. A scalar scales
/// each lane independently in the quartic extension.
pub trait WhirScale {
    fn scale(&self, value: body::Scalar, point: u64) -> body::Scalar;
    fn square(&self, point: u64) -> u64;
}

/// Fold a bit-reversed pair at x and -x using the supplied reciprocal of x.
pub fn whir_pair<M: WhirField + WhirScale>(
    math: &M,
    a: body::Scalar,
    b: body::Scalar,
    alpha: body::Scalar,
    inverse: u64,
) -> body::Scalar {
    let factor = math.scale(alpha, inverse);
    let twice = math.mac(factor, math.sub(a, b), math.add(a, b));
    math.scale(twice, 0x7fff_ffff_8000_0001)
}

fn whir_layer64<M: WhirField + WhirScale>(
    math: &M,
    row: &mut [body::Scalar; 64],
    half: usize,
    point: u64,
) {
    let mut i = 0;
    while i < half {
        let a = row[2 * i];
        let b = row[2 * i + 1];
        row[i] = math.add(a, math.scale(math.sub(b, a), point));
        i += 1;
    }
}

/// Evaluate the multilinear table at x, x², ..., x³² in six layers.
pub fn whir_eval64<M: WhirField + WhirScale>(
    math: &M,
    mut row: [body::Scalar; 64],
    mut point: u64,
) -> body::Scalar {
    let mut half = 32;
    loop {
        whir_layer64(math, &mut row, half, point);
        if half == 1 {
            return row[0];
        }
        point = math.square(point);
        half /= 2;
    }
}

/// Check the remaining scalar claim using the reconstructed weights.
pub fn whir_dot64<M: WhirField>(
    math: &M,
    row: &[body::Scalar; 64],
    weights: &[body::Scalar; 64],
    claim: body::Scalar,
) -> bool {
    let mut sum = [0; 4];
    let mut i = 0;
    while i < 64 {
        sum = math.mac(row[i], weights[i], sum);
        i += 1;
    }
    whir_same(sum, claim)
}

/// Points in the bit-reversed Goldilocks domain and their reciprocals.
pub trait WhirDomain {
    fn point(&self, position: usize, bits: usize) -> Option<u64>;
    fn inverse(&self, position: usize, bits: usize) -> Option<u64>;
}

fn whir_compare_one<M: WhirField + WhirScale + WhirDomain>(
    math: &M,
    poly: &[body::Scalar; 64],
    alpha: body::Scalar,
    position: usize,
    pair: &[body::Scalar; 2],
) -> bool {
    if position >= 8192 {
        return false;
    }
    let Some(inv) = math.inverse(2 * position, 14) else {
        return false;
    };
    let Some(x) = math.point(position, 13) else {
        return false;
    };
    let y = whir_pair(math, pair[0], pair[1], alpha, inv);
    whir_same(y, whir_eval64(math, *poly, x))
}

// The opening check has already established equal lengths and sorted,
// distinct positions in range. In particular a short block list fails
// before any polynomial comparisons.
fn whir_compare<M: WhirField + WhirScale + WhirDomain>(
    math: &M,
    proof: &body::Final,
    alpha: body::Scalar,
    ids: &Vec<usize>,
) -> bool {
    let mut i = 0;
    while i < ids.len() {
        if !whir_compare_one(math, &proof.poly, alpha, ids[i], &proof.opening.blocks[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Authenticate the last opening, compare the folded symbols against
/// the terminal polynomial and check the remaining weighted claim.
pub fn whir_finish<D: ChallengeOracle + ForkOracle, M: WhirField + WhirScale + WhirDomain>(
    domain: &D,
    math: &M,
    post: Vec<u8>,
    root: &body::Hash,
    proof: &body::Final,
    alpha: body::Scalar,
    weights: &[body::Scalar; 64],
    claim: body::Scalar,
) -> bool {
    let Some(ids) = whir_open_last(domain, post, root, proof) else {
        return false;
    };
    if !whir_compare(math, proof, alpha, &ids) {
        return false;
    }
    whir_dot64(math, &proof.poly, weights, claim)
}

fn whir_pair_layer<M: WhirField + WhirScale + WhirDomain, const W: usize>(
    math: &M,
    row: &mut [body::Scalar; W],
    width: usize,
    depth: usize,
    position: usize,
    alpha: body::Scalar,
) -> bool {
    let offset = position * width;
    let half = width / 2;
    let mut j = 0;
    while j < half {
        let left = 2 * j;
        let Some(inv) = math.inverse(offset + left, depth) else {
            return false;
        };
        row[j] = whir_pair(math, row[left], row[left + 1], alpha, inv);
        j += 1;
    }
    true
}

/// Fold one authenticated block without expanding the whole codeword.
/// Each layer consumes just the prefix produced by the previous layer.
pub fn whir_fold<M: WhirField + WhirScale + WhirDomain, const W: usize, const K: usize>(
    math: &M,
    mut row: [body::Scalar; W],
    bits: usize,
    position: usize,
    alphas: &[body::Scalar; K],
) -> Option<body::Scalar> {
    if K > 3 || W != 1 << K || bits > 15 || position >= 1 << bits {
        return None;
    }
    let mut width = W;
    let mut i = 0;
    while i < K {
        if !whir_pair_layer(math, &mut row, width, bits + (K - i), position, alphas[i]) {
            return None;
        }
        width /= 2;
        i += 1;
    }
    Some(row[0])
}

/// Accumulate one base-field word in all four lanes without an
/// intermediate reduction to canonical representatives.
pub trait WhirMix {
    fn scaled_sum(&self, acc: body::Scalar, power: body::Scalar, word: u64) -> body::Scalar;
}

pub struct WhirPowers {
    eta: body::Scalar,
    square: body::Scalar,
    cube: body::Scalar,
    fourth: body::Scalar,
}

/// The powers are shared by every block of the base opening.
pub fn whir_powers<M: WhirField>(math: &M, eta: body::Scalar) -> WhirPowers {
    let square = math.mac(eta, eta, [0; 4]);
    let cube = math.mac(square, eta, [0; 4]);
    let fourth = math.mac(square, square, [0; 4]);
    WhirPowers {
        eta,
        square,
        cube,
        fourth,
    }
}

fn whir_column<M: WhirField + WhirMix>(
    math: &M,
    powers: &WhirPowers,
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    mask: body::Scalar,
) -> body::Scalar {
    let x = math.scaled_sum([a, 0, 0, 0], powers.eta, b);
    let y = math.scaled_sum(x, powers.square, c);
    let z = math.scaled_sum(y, powers.cube, d);
    math.mac(powers.fourth, mask, z)
}

// A WHG1 leaf stores four symbols for each lane in sequence.
fn whir_block<M: WhirField + WhirMix>(
    math: &M,
    powers: &WhirPowers,
    a: &[u64; 4],
    b: &[u64; 4],
    c: &[u64; 4],
    d: &[u64; 4],
    mask: &[u64; 16],
) -> [body::Scalar; 4] {
    let mut row = [[0; 4]; 4];
    let mut j = 0;
    while j < 4 {
        let m = [mask[j], mask[4 + j], mask[8 + j], mask[12 + j]];
        row[j] = whir_column(math, powers, a[j], b[j], c[j], d[j], m);
        j += 1;
    }
    row
}

/// Mix the authenticated base opening before folding. The caller has
/// checked every row length and the mask length against the unique IDs.
pub fn whir_mix_leaf<M: WhirField + WhirMix>(
    math: &M,
    powers: &WhirPowers,
    opening: &body::Base,
    i: usize,
) -> [body::Scalar; 4] {
    whir_block(
        math,
        powers,
        &opening.rows[0][i],
        &opening.rows[1][i],
        &opening.rows[2][i],
        &opening.rows[3][i],
        &opening.masks[i],
    )
}

// Return the ordinal in an authenticated, sorted opening. The upper
// endpoint stays exclusive, including when the identifier is absent.
fn whir_slot(unique: &Vec<usize>, position: usize) -> Option<usize> {
    let mut lo = 0;
    let mut hi = unique.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let x = unique[mid];
        if x == position {
            return Some(mid);
        }
        if x < position {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

/// Visit the OOD reply, then every draw in transcript order. Repeated
/// draws consume separate powers of gamma but share the folded value.
pub fn whir_shift_claim<M: WhirField, const K: usize, const T: usize>(
    math: &M,
    round: &WhirRound<K, T>,
    evaluation: body::Scalar,
    folded: &Vec<body::Scalar>,
) -> Option<body::Scalar> {
    if folded.len() != round.unique.len() {
        return None;
    }
    let gamma = round.reply.gamma;
    let mut power = gamma;
    let mut claim = math.mac(power, evaluation, round.claim);
    let mut i = 0;
    while i < T {
        let Some(j) = whir_slot(&round.unique, round.reply.ordered[i]) else {
            return None;
        };
        power = math.mac(power, gamma, [0; 4]);
        claim = math.mac(power, folded[j], claim);
        i += 1;
    }
    Some(claim)
}

/// Called after whir_first authenticated all five columns and lengths.
/// Fold each distinct block once, then replay the ordered draws.
pub fn whir_base_claim<M: WhirField + WhirScale + WhirDomain + WhirMix>(
    math: &M,
    round: &WhirRound<2, 106>,
    eta: body::Scalar,
    evaluation: body::Scalar,
    opening: &body::Base,
) -> Option<body::Scalar> {
    let powers = whir_powers(math, eta);
    let mut values = Vec::with_capacity(round.unique.len());
    let mut j = 0;
    while j < round.unique.len() {
        let block = whir_mix_leaf(math, &powers, opening, j);
        let Some(value) = whir_fold(math, block, 15, round.unique[j], &round.alphas) else {
            return None;
        };
        values.push(value);
        j += 1;
    }
    whir_shift_claim(math, round, evaluation, &values)
}

/// Called after whir_later authenticated the extension opening.
pub fn whir_later_claim<M: WhirField + WhirScale + WhirDomain, const T: usize>(
    math: &M,
    round: &WhirRound<3, T>,
    bits: usize,
    evaluation: body::Scalar,
    opening: &body::Opening<8>,
) -> Option<body::Scalar> {
    let mut values = Vec::with_capacity(round.unique.len());
    let mut j = 0;
    while j < round.unique.len() {
        let Some(value) = whir_fold(
            math,
            opening.blocks[j],
            bits,
            round.unique[j],
            &round.alphas,
        ) else {
            return None;
        };
        values.push(value);
        j += 1;
    }
    whir_shift_claim(math, round, evaluation, &values)
}

/// The prover and verifier share the in-place weight operations.
pub trait WhirWeights {
    fn bind(&self, weights: &mut [body::Scalar; 32768], half: usize, alpha: body::Scalar) -> bool;
    fn add64(
        &self,
        weights: &mut [body::Scalar; 32768],
        power: body::Scalar,
        point: body::Scalar,
        base: bool,
    );
}

pub fn whir_alphas(
    x: &[body::Scalar; 2],
    y: &[body::Scalar; 3],
    z: &[body::Scalar; 3],
    last: body::Scalar,
) -> [body::Scalar; 9] {
    [x[0], x[1], y[0], y[1], y[2], z[0], z[1], z[2], last]
}

/// Fold only the original public weights. The three shifts can be
/// applied separately once the active prefix has shrunk to 64 cells.
pub fn whir_compact<M: WhirWeights>(
    math: &M,
    weights: &mut [body::Scalar; 32768],
    challenges: &[body::Scalar; 9],
) -> bool {
    let mut size = 32768;
    let mut i = 0;
    while i < 9 {
        size /= 2;
        if !math.bind(weights, size, challenges[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn whir_weights64(weights: &[body::Scalar; 32768]) -> [body::Scalar; 64] {
    let mut out = [[0; 4]; 64];
    let mut i = 0;
    while i < 64 {
        out[i] = weights[i];
        i += 1;
    }
    out
}

// Fold a Boolean evaluation weight through the remaining challenges.
// For base points all higher lanes of both z and 2*z-1 are zero.
fn whir_transport<M: WhirField + WhirScale>(
    math: &M,
    z: body::Scalar,
    power: body::Scalar,
    alpha: body::Scalar,
    base: bool,
) -> (body::Scalar, body::Scalar) {
    let low = math.sub([1, 0, 0, 0], z);
    let slope = math.sub(z, low);
    let factor = if base {
        math.add(math.scale(alpha, slope[0]), low)
    } else {
        math.mac(alpha, slope, low)
    };
    let squared = if base {
        math.scale(z, z[0])
    } else {
        math.mac(z, z, [0; 4])
    };
    (squared, math.mac(power, factor, [0; 4]))
}

/// Add the contribution of one saved point directly at dimension six.
/// The caller supplies the offset after its stage (2, 5, or 8).
pub fn whir_propagate<M: WhirField + WhirScale + WhirWeights>(
    math: &M,
    weights: &mut [body::Scalar; 32768],
    challenges: &[body::Scalar; 9],
    mut start: usize,
    mut point: body::Scalar,
    mut power: body::Scalar,
    base: bool,
) {
    while start < 9 {
        (point, power) = whir_transport(math, point, power, challenges[start], base);
        start += 1;
    }
    math.add64(weights, power, point, base);
}

/// Only the ordered points and the challenge are needed once the claim
/// has been advanced. The transcript buffer can move to the next round.
pub struct WhirSaved<const T: usize> {
    ordered: [usize; T],
    point: body::Scalar,
    gamma: body::Scalar,
}

pub fn whir_save<const T: usize>(reply: &WhirReply<T>) -> WhirSaved<T> {
    WhirSaved {
        ordered: reply.ordered,
        point: reply.point,
        gamma: reply.gamma,
    }
}

pub fn whir_accumulate<M: WhirField + WhirScale + WhirWeights + WhirDomain, const T: usize>(
    math: &M,
    weights: &mut [body::Scalar; 32768],
    challenges: &[body::Scalar; 9],
    start: usize,
    bits: usize,
    saved: &WhirSaved<T>,
) -> bool {
    let mut power = saved.gamma;
    whir_propagate(math, weights, challenges, start, saved.point, power, false);
    let mut i = 0;
    while i < T {
        let Some(x) = math.point(saved.ordered[i], bits) else {
            return false;
        };
        power = math.mac(power, saved.gamma, [0; 4]);
        whir_propagate(math, weights, challenges, start, [x, 0, 0, 0], power, true);
        i += 1;
    }
    true
}

pub fn whir_rebuild<M: WhirField + WhirScale + WhirWeights + WhirDomain>(
    math: &M,
    weights: &mut [body::Scalar; 32768],
    challenges: &[body::Scalar; 9],
    first: &WhirSaved<106>,
    second: &WhirSaved<78>,
    third: &WhirSaved<47>,
) -> Option<[body::Scalar; 64]> {
    if !whir_compact(math, weights, challenges)
        || !whir_accumulate(math, weights, challenges, 2, 15, first)
        || !whir_accumulate(math, weights, challenges, 5, 13, second)
        || !whir_accumulate(math, weights, challenges, 8, 12, third)
    {
        return None;
    }
    Some(whir_weights64(weights))
}

/// Data retained across rounds for the terminal weight check. The sorted
/// paths and the old transcript buffer are no longer needed here.
pub struct WhirCarry<const K: usize, const T: usize> {
    pub alphas: [body::Scalar; K],
    pub saved: WhirSaved<T>,
    pub checks: usize,
    pub exchange: usize,
    pub distinct: usize,
}

pub struct WhirStep<const K: usize, const T: usize> {
    pub post: Vec<u8>,
    pub claim: body::Scalar,
    pub carry: WhirCarry<K, T>,
}

fn whir_step<const K: usize, const T: usize>(
    round: WhirRound<K, T>,
    claim: body::Scalar,
) -> WhirStep<K, T> {
    let carry = WhirCarry {
        alphas: round.alphas,
        saved: whir_save(&round.reply),
        checks: round.check_trials,
        exchange: round.reply.trials,
        distinct: round.unique.len(),
    };
    WhirStep {
        post: round.reply.post,
        claim,
        carry,
    }
}

#[inline]
fn whir_start_claim<M: WhirField + WhirScale + WhirDomain + WhirMix>(
    math: &M,
    verified: Option<WhirRound<2, 106>>,
    eta: body::Scalar,
    proof: &body::Proof,
) -> Option<WhirStep<2, 106>> {
    let Some(round) = verified else {
        return None;
    };
    let Some(next) = whir_base_claim(math, &round, eta, proof.initial.ood, &proof.first_path)
    else {
        return None;
    };
    Some(whir_step(round, next))
}

#[allow(clippy::too_many_arguments)]
pub fn whir_start<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain + WhirMix,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    post: Vec<u8>,
    claim: body::Scalar,
    roots: &[body::Hash; 4],
    mask_root: &body::Hash,
    eta: body::Scalar,
    proof: &body::Proof,
) -> Option<WhirStep<2, 106>> {
    let verified = whir_first::<S, D, M, 848, 106>(
        domain,
        math,
        descriptor,
        &proof.initial,
        post,
        claim,
        roots,
        mask_root,
        &proof.first_path,
    );
    whir_start_claim(math, verified, eta, proof)
}

#[allow(clippy::too_many_arguments)]
pub fn whir_advance<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain,
    const N: usize,
    const T: usize,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    r: u8,
    stage: &body::Stage<3>,
    post: Vec<u8>,
    claim: body::Scalar,
    mask: u64,
    root: &body::Hash,
    bits: usize,
    opening: &body::Opening<8>,
) -> Option<WhirStep<3, T>> {
    let Some(round) = whir_later::<S, D, M, N, T>(
        domain, math, descriptor, r, stage, post, claim, mask, root, bits, opening,
    ) else {
        return None;
    };
    let Some(next) = whir_later_claim(math, &round, bits, stage.ood, opening) else {
        return None;
    };
    Some(whir_step(round, next))
}

/// Retain the work needed for the accepted stages without storing
/// another transcript or the opened cells.
pub struct WhirCounts {
    /// Scalar sampling trials in the four groups of quadratic checks.
    pub checks: [usize; 4],
    /// Sampling trials in each of the three shift exchanges.
    pub exchange: [usize; 3],
    /// Distinct authenticated positions in each shift, after deduplication.
    pub distinct: [usize; 3],
}

pub fn whir_last<S, D: LiveXof<S>, M: WhirField>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    post: Vec<u8>,
    claim: body::Scalar,
    proof: &body::Proof,
) -> Option<WhirChecks<1>> {
    whir_checks(domain, math, descriptor, 3, &[proof.terminal], post, claim)
}

#[allow(clippy::too_many_arguments)]
pub fn whir_close<
    D: ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain + WhirWeights,
>(
    domain: &D,
    math: &M,
    proof: &body::Proof,
    weights: &mut [body::Scalar; 32768],
    first: &WhirCarry<2, 106>,
    second: &WhirCarry<3, 78>,
    third: &WhirCarry<3, 47>,
    last: WhirChecks<1>,
) -> Option<WhirCounts> {
    let alpha = last.alphas[0];
    let challenges = whir_alphas(&first.alphas, &second.alphas, &third.alphas, alpha);
    let Some(active) = whir_rebuild(
        math,
        weights,
        &challenges,
        &first.saved,
        &second.saved,
        &third.saved,
    ) else {
        return None;
    };
    if !whir_finish(
        domain,
        math,
        last.post,
        &proof.third.next_root,
        &proof.last,
        alpha,
        &active,
        last.claim,
    ) {
        return None;
    }
    Some(WhirCounts {
        checks: [first.checks, second.checks, third.checks, last.trials],
        exchange: [first.exchange, second.exchange, third.exchange],
        distinct: [first.distinct, second.distinct, third.distinct],
    })
}

fn whir_second<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    post: Vec<u8>,
    claim: body::Scalar,
    proof: &body::Proof,
) -> Option<WhirStep<3, 78>> {
    whir_advance::<S, D, M, 624, 78>(
        domain,
        math,
        descriptor,
        1,
        &proof.second,
        post,
        claim,
        8191,
        &proof.initial.next_root,
        13,
        &proof.second_path,
    )
}

fn whir_third<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    post: Vec<u8>,
    claim: body::Scalar,
    proof: &body::Proof,
) -> Option<WhirStep<3, 47>> {
    whir_advance::<S, D, M, 376, 47>(
        domain,
        math,
        descriptor,
        2,
        &proof.third,
        post,
        claim,
        4095,
        &proof.second.next_root,
        12,
        &proof.third_path,
    )
}

/// Check the entire registered WHIR continuation after eta. The caller
/// derives the initial public state and checks the four-path table.
/// Weights are consumed as scratch even when the proof is rejected.
#[allow(clippy::too_many_arguments)]
pub fn whir_verify<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain + WhirMix + WhirWeights,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    post: Vec<u8>,
    claim: body::Scalar,
    roots: &[body::Hash; 4],
    mask_root: &body::Hash,
    eta: body::Scalar,
    proof: &body::Proof,
    weights: &mut [body::Scalar; 32768],
) -> Option<WhirCounts> {
    let Some(first) = whir_start(
        domain, math, descriptor, post, claim, roots, mask_root, eta, proof,
    ) else {
        return None;
    };
    let Some(second) = whir_second(domain, math, descriptor, first.post, first.claim, proof) else {
        return None;
    };
    let Some(third) = whir_third(domain, math, descriptor, second.post, second.claim, proof) else {
        return None;
    };
    let Some(last) = whir_last(domain, math, descriptor, third.post, third.claim, proof) else {
        return None;
    };
    whir_close(
        domain,
        math,
        proof,
        weights,
        &first.carry,
        &second.carry,
        &third.carry,
        last,
    )
}

// Cubic messages arrive as raw limbs. Absorb those bytes and reduce
// only inside field arithmetic. The first sum supplies the initial
// opening claim, which the folded public column will bind.
fn whir_cubic_sum<M: WhirField>(math: &M, p: &[body::Scalar; 4]) -> body::Scalar {
    math.add(math.add(math.add(math.add(p[0], p[0]), p[1]), p[2]), p[3])
}

fn whir_cubic_at<M: WhirField>(math: &M, p: &[body::Scalar; 4], z: body::Scalar) -> body::Scalar {
    math.mac(z, math.mac(z, math.mac(z, p[3], p[2]), p[1]), p[0])
}

fn whir_cubic_draw<S, D: LiveXof<S>>(
    domain: &D,
    mut post: Vec<u8>,
    descriptor: &[u8; 1158],
    i: u8,
    p: &[body::Scalar; 4],
) -> Option<(Vec<u8>, body::Scalar, usize)> {
    let Some(frame) = gate_poly_frame(i, p) else {
        return None;
    };
    post.extend_from_slice(&frame);
    live_scalar(domain, post, descriptor, b"AuxZkBatch gate sc z", 9)
}

fn whir_cubics<S, D: LiveXof<S>, M: WhirField>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    mut post: Vec<u8>,
    gate: &body::Gate,
    mut claim: body::Scalar,
) -> Option<WhirChecks<11>> {
    let mut alphas = [[0; 4]; 11];
    let mut trials = 0;
    let mut i = 0;
    loop {
        if i >= 11 {
            post.extend_from_slice(&gate_end_frame(&gate.sent));
            return Some(WhirChecks {
                post,
                claim,
                alphas,
                trials,
            });
        }
        let p = &gate.polys[i];
        if !whir_same(whir_cubic_sum(math, p), claim) {
            return None;
        }
        let Some((next, z, used)) = whir_cubic_draw(domain, post, descriptor, i as u8, p) else {
            return None;
        };
        post = next;
        trials += used;
        alphas[i] = z;
        claim = whir_cubic_at(math, p, z);
        i += 1;
    }
}

/// Gate challenges and running claims used by the public opening matrix.
pub struct WhirGate {
    pub r: [body::Scalar; 11],
    pub rho: body::Scalar,
    pub initial: body::Scalar,
    pub seeds: usize,
    pub checked: WhirChecks<11>,
}

pub fn whir_gate<S, D: LiveXof<S>, M: WhirField>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    post: Vec<u8>,
    gate: &body::Gate,
) -> Option<WhirGate> {
    let Some(seeds) = gate_seeds(domain, post, descriptor, 9, &gate.y) else {
        return None;
    };
    let initial = whir_cubic_sum(math, &gate.polys[0]);
    let Some(checked) = whir_cubics(domain, math, descriptor, seeds.input, gate, initial) else {
        return None;
    };
    Some(WhirGate {
        r: seeds.point,
        rho: seeds.rho,
        seeds: seeds.trials,
        initial,
        checked,
    })
}

/// Transcript prefix before the instance and mask frames.
pub struct WhirBatch {
    pub post: Vec<u8>,
    pub lin: body::Scalar,
    pub fold: body::Scalar,
    pub beta: body::Scalar,
    pub r: [body::Scalar; 11],
    pub rho: body::Scalar,
    pub z: [body::Scalar; 11],
    pub initial: body::Scalar,
    pub terminal: body::Scalar,
    pub trials: usize,
}

// Keep the array-to-vector conversion inside the extraction boundary.
fn whir_cross(x: &[body::Scalar; 12]) -> Vec<body::Scalar> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < 12 {
        out.push(x[i]);
        i += 1;
    }
    out
}

/// Replay the child fork and the gate verifier on the supplied raw
/// messages. The two multiplicity claims come from the lookup prefix.
#[allow(clippy::too_many_arguments)]
pub fn whir_batch<S, D: LiveXof<S> + ForkOracle, M: WhirField>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    frames: &ForkFrames,
    prior: Vec<u8>,
    f: &ForkFinish,
    br: &body::Scalar,
    ks: &body::Scalar,
    b: &body::Body,
) -> Option<WhirBatch> {
    let child = fork_child(domain, prior, f, frames);
    let Some((pre, lin, first)) = gate_linear(domain, child, descriptor, 9, br, ks) else {
        return None;
    };
    let Some(gate) = whir_gate(domain, math, descriptor, pre, &b.gates) else {
        return None;
    };
    let Some((folded, fold, middle)) = gate_fold(domain, gate.checked.post, descriptor, 9) else {
        return None;
    };
    let Some((post, beta, last)) = gate_beta(domain, folded, descriptor, 9, &whir_cross(&b.cross))
    else {
        return None;
    };
    Some(WhirBatch {
        post,
        lin,
        fold,
        beta,
        r: gate.r,
        rho: gate.rho,
        z: gate.checked.alphas,
        initial: gate.initial,
        terminal: gate.checked.claim,
        trials: first + gate.seeds + gate.checked.trials + middle + last,
    })
}

// A Goldilocks element has a second u64 representative precisely
// when its canonical value is below 2^32 - 1.
fn whir_represent(x: u64, upper: bool) -> u64 {
    if upper && x < 4294967295 {
        x + 18446744069414584321
    } else {
        x
    }
}

fn whir_represent_row(x: &body::Scalar, flags: u16, i: usize) -> body::Scalar {
    [
        whir_represent(x[0], body::flag(flags, i, 0)),
        whir_represent(x[1], body::flag(flags, i, 1)),
        whir_represent(x[2], body::flag(flags, i, 2)),
        whir_represent(x[3], body::flag(flags, i, 3)),
    ]
}

/// Restore the submitted representatives before absorbing the instance.
pub fn whir_represent_claims(x: &[body::Scalar; 4], flags: u16) -> [body::Scalar; 4] {
    [
        whir_represent_row(&x[0], flags, 0),
        whir_represent_row(&x[1], flags, 1),
        whir_represent_row(&x[2], flags, 2),
        whir_represent_row(&x[3], flags, 3),
    ]
}

/// The registered prover installs four independent commitments, even
/// if two root digests happen to agree.
pub fn whir_roots(f: &ForkFinish) -> [body::Hash; 4] {
    [f.aux, f.rotation, f.switching, f.gate_c]
}

fn whir_singleton(root: &body::Hash, row: &body::Descriptor) -> bool {
    row.slot == 0 && row.count == 1 && replay_matches(root, row.tree)
}

/// Restrict the registered backend to precisely its installed layout.
/// Do not authenticate a multirow descriptor as a singleton.
pub fn whir_layout(roots: &[body::Hash; 4], b: &body::Body) -> bool {
    b.proof.first_path.paths.len() == 4
        && whir_singleton(&roots[0], &b.groups[0])
        && whir_singleton(&roots[1], &b.groups[1])
        && whir_singleton(&roots[2], &b.groups[2])
        && whir_singleton(&roots[3], &b.groups[3])
}

/// Arithmetic shared with the prover. All control over supplied
/// messages and the choice of representatives stays in this module.
pub trait WhirMatrix {
    fn equality(&self, r: &[body::Scalar; 11], z: &[body::Scalar; 11]) -> body::Scalar;
    #[allow(clippy::too_many_arguments)]
    fn diagonal(
        &self,
        fold: body::Scalar,
        rho: body::Scalar,
        eq: body::Scalar,
        y: body::Scalar,
        sent: &[body::Scalar; 4],
        initial: body::Scalar,
        terminal: body::Scalar,
        constants: &[body::Scalar; 3],
    ) -> body::Scalar;
    #[allow(clippy::too_many_arguments)]
    fn claims(
        &self,
        beta: body::Scalar,
        aux: body::Scalar,
        br: body::Scalar,
        ks: body::Scalar,
        y: body::Scalar,
        fold: body::Scalar,
        terminal: body::Scalar,
        cross: &[body::Scalar; 12],
    ) -> [body::Scalar; 4];
    fn sigma(
        &self,
        eta: body::Scalar,
        values: &[body::Scalar; 4],
        mask: body::Scalar,
    ) -> body::Scalar;
    fn weights(
        &self,
        beta: body::Scalar,
        aux: &mut [body::Scalar; 32768],
        br: &[body::Scalar; 1534],
        ks: &[body::Scalar; 255],
        gate: &[body::Scalar; 32768],
    );
}

fn whir_claims<M: WhirMatrix>(
    math: &M,
    x: &WhirBatch,
    b: &body::Body,
    constants: &[body::Scalar; 3],
    br: body::Scalar,
    ks: body::Scalar,
) -> [body::Scalar; 4] {
    let eq = math.equality(&x.r, &x.z);
    let d = math.diagonal(
        x.fold,
        x.rho,
        eq,
        b.gates.y,
        &b.gates.sent,
        x.initial,
        x.terminal,
        constants,
    );
    let values = math.claims(
        x.beta,
        d,
        br,
        ks,
        b.gates.y,
        x.fold,
        b.gates.sent[2],
        &b.cross,
    );
    whir_represent_claims(&values, b.flags)
}

pub struct WhirReady {
    pub post: Vec<u8>,
    pub eta: body::Scalar,
    pub sigma: body::Scalar,
    pub trials: usize,
}

/// Finish the registered child transcript after checking whir_layout.
#[allow(clippy::too_many_arguments)]
pub fn whir_instance<S, D: LiveXof<S>, M: WhirMatrix>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    f: &ForkFinish,
    x: WhirBatch,
    b: &body::Body,
    constants: &[body::Scalar; 3],
    br: body::Scalar,
    ks: body::Scalar,
) -> Option<WhirReady> {
    let values = whir_claims(math, &x, b, constants, br, ks);
    let Some((post, eta, trials)) =
        instance_eta(domain, x.post, descriptor, 9, f, &values, &b.root, &b.mask)
    else {
        return None;
    };
    Some(WhirReady {
        post,
        eta,
        sigma: math.sigma(eta, &values, b.mask),
        trials: x.trials + trials,
    })
}

/// The service, never the submitted body, supplies public columns.
/// They depend on the replayed challenge vector and registered circuit.
pub trait WhirColumns {
    fn columns(
        &self,
        x: &WhirBatch,
        aux: &mut [body::Scalar; 32768],
        gate: &mut [body::Scalar; 32768],
    ) -> Option<[body::Scalar; 3]>;
}

/// Work counters for an accepted response after parent replay.
pub struct WhirReport {
    /// Sampling trials in the gate and opening batches through eta.
    pub prefix: usize,
    /// Checks, exchanges and positions in the continuation.
    pub rounds: WhirCounts,
}

#[allow(clippy::too_many_arguments)]
fn whir_tail<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain + WhirMix + WhirWeights + WhirMatrix,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    ready: WhirReady,
    beta: body::Scalar,
    b: &body::Body,
    roots: &[body::Hash; 4],
    br: &[body::Scalar; 1534],
    ks: &[body::Scalar; 255],
    aux: &mut [body::Scalar; 32768],
    gate: &[body::Scalar; 32768],
) -> Option<WhirReport> {
    math.weights(beta, aux, br, ks, gate);
    let Some(rounds) = whir_verify(
        domain,
        math,
        descriptor,
        ready.post,
        ready.sigma,
        roots,
        &b.root,
        ready.eta,
        &b.proof,
        aux,
    ) else {
        return None;
    };
    Some(WhirReport {
        prefix: ready.trials,
        rounds,
    })
}

#[allow(clippy::too_many_arguments)]
fn whir_body<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain + WhirMix + WhirWeights + WhirMatrix,
    L: WhirColumns,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    f: &ForkFinish,
    x: WhirBatch,
    b: &body::Body,
    roots: &[body::Hash; 4],
    left: body::Scalar,
    right: body::Scalar,
    br: &[body::Scalar; 1534],
    ks: &[body::Scalar; 255],
    source: &L,
    aux: &mut [body::Scalar; 32768],
    gate: &mut [body::Scalar; 32768],
) -> Option<WhirReport> {
    let Some(constants) = source.columns(&x, aux, gate) else {
        return None;
    };
    let beta = x.beta;
    let Some(ready) = whir_instance(domain, math, descriptor, f, x, b, &constants, left, right)
    else {
        return None;
    };
    whir_tail(
        domain, math, descriptor, ready, beta, b, roots, br, ks, aux, gate,
    )
}

/// Registered response from the end of the parent replay.
/// Reject unsupported group layouts before starting the child fork.
#[allow(clippy::too_many_arguments)]
pub fn whir_respond<
    S,
    D: LiveXof<S> + ChallengeOracle + ForkOracle,
    M: WhirField + WhirScale + WhirDomain + WhirMix + WhirWeights + WhirMatrix,
    L: WhirColumns,
>(
    domain: &D,
    math: &M,
    descriptor: &[u8; 1158],
    frames: &ForkFrames,
    prior: Vec<u8>,
    f: &ForkFinish,
    b: &body::Body,
    left: body::Scalar,
    right: body::Scalar,
    br: &[body::Scalar; 1534],
    ks: &[body::Scalar; 255],
    source: &L,
    aux: &mut [body::Scalar; 32768],
    gate: &mut [body::Scalar; 32768],
) -> Option<WhirReport> {
    let roots = whir_roots(f);
    if !whir_layout(&roots, b) {
        return None;
    }
    let Some(x) = whir_batch(domain, math, descriptor, frames, prior, f, &left, &right, b) else {
        return None;
    };
    whir_body(
        domain, math, descriptor, f, x, b, &roots, left, right, br, ks, source, aux, gate,
    )
}

// The retained decoder is tied to one output and one ordered parent
// history. Reject a mismatch before allocating any opening scratch.
fn whir_output(expected: &[u64; 729], provided: &[u64; 729]) -> bool {
    let mut i = 0;
    while i < 729 {
        if expected[i] != provided[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub fn whir_matches(
    expected: &[u64; 729],
    prior: &[u8],
    provided: &[u64; 729],
    fields: &body::Fields,
) -> bool {
    if fields.prefix.len() != prior.len() {
        return false;
    }
    if !whir_output(expected, provided) {
        return false;
    }
    same_prefix(&fields.prefix, prior)
}

/// Trusted verifier state prepared on the same recorded installation as
/// the prover. This trait is supplied by the service, never by a request.
pub trait InstalledVerifier<Q> {
    /// Slot and salt copied at installation time.
    fn binding(&self) -> (u64, Salt);
    /// Check a candidate with fresh scratch.
    fn accepts(&self, request: &Q) -> bool;
}

/// Select exactly one verifier. In particular, a repeated salt on another
/// slot does not authorize the other installation.
pub fn verify_installed<Q, V: InstalledVerifier<Q>>(
    domain: Domain,
    entries: &[Option<V>],
    request: &Q,
) -> bool {
    let Domain::Online(index, salt) = domain else {
        return false;
    };
    if index >= entries.len() as u64 {
        return false;
    }
    let Some(verifier) = &entries[index as usize] else {
        return false;
    };
    let (bound, recorded) = verifier.binding();
    if index != bound {
        return false;
    }
    let mut i = 0;
    while i < 32 {
        if salt[i] != recorded[i] {
            return false;
        }
        i += 1;
    }
    verifier.accepts(request)
}

/// Borrow all client data through the initial credit and registry checks.
pub struct Submitted<'a> {
    pub inputs: &'a Inputs,
    pub output: &'a [u64; 729],
    pub fields: &'a [u8],
}

pub fn matches_submitted(pair: &Inputs, request: &Submitted<'_>) -> bool {
    same_inputs(pair, request.inputs)
}

/// Immutable data and proof checker held by one installed verifier.
pub trait StoredBody {
    fn registration(&self) -> (u64, Salt);
    fn expected(&self) -> &[u64; 729];
    fn prior(&self) -> &[u8];
    fn check(&self, body: &body::Body) -> Option<WhirReport>;
}

pub fn verify_response<V: StoredBody>(
    verifier: &V,
    output: &[u64; 729],
    fields: &body::Fields,
) -> Option<WhirReport> {
    if !whir_matches(verifier.expected(), verifier.prior(), output, fields) {
        return None;
    }
    verifier.check(&fields.body)
}

pub fn verify_bytes<V: StoredBody>(
    verifier: &V,
    output: &[u64; 729],
    fields: &[u8],
) -> Option<WhirReport> {
    let Some(message) = transport::response(verifier.expected(), verifier.prior(), output, fields)
    else {
        return None;
    };
    verifier.check(&message)
}

impl<V: StoredBody> InstalledVerifier<Submitted<'_>> for Box<V> {
    fn binding(&self) -> (u64, Salt) {
        self.registration()
    }

    fn accepts(&self, request: &Submitted<'_>) -> bool {
        verify_bytes(&**self, request.output, request.fields).is_some()
    }
}

#[path = "work.rs"]
pub mod work;

#[path = "control.rs"]
pub mod control;

#[path = "retained.rs"]
pub(crate) mod retained;

#[path = "groups.rs"]
pub(crate) mod groups;

#[path = "merkle.rs"]
pub(crate) mod merkle;

#[path = "product.rs"]
pub(crate) mod product;

#[path = "accumulator.rs"]
pub(crate) mod accumulator;

#[path = "pbs.rs"]
pub(crate) mod pbs;

#[path = "row_access.rs"]
pub(crate) mod row_access;

#[path = "key_setup.rs"]
pub(crate) mod key_setup;

#[path = "mining.rs"]
pub(crate) mod mining;

#[path = "xof.rs"]
pub(crate) mod xof;

#[path = "leaf_hash.rs"]
pub(crate) mod leaf_hash;

#[path = "retry.rs"]
pub(crate) mod retry;

#[path = "resources.rs"]
pub(crate) mod resources;

#[path = "clock.rs"]
pub mod clock;

#[path = "commitments.rs"]
pub(crate) mod commitments;

#[path = "device.rs"]
pub(crate) mod device;

#[path = "traffic.rs"]
pub(crate) mod traffic;

#[path = "tree_fold.rs"]
pub(crate) mod tree_fold;

#[path = "ledger.rs"]
pub(crate) mod ledger;

#[path = "retained_tree.rs"]
pub(crate) mod retained_tree;

#[path = "leaf_pack.rs"]
pub(crate) mod leaf_pack;

#[path = "opening_set.rs"]
pub(crate) mod opening_set;

#[path = "transform_input.rs"]
pub(crate) mod transform_input;

#[path = "batch_client.rs"]
pub(crate) mod batch_client;

#[path = "batch_price.rs"]
pub(crate) mod batch_price;

#[path = "journal.rs"]
pub(crate) mod journal;

#[path = "owner.rs"]
pub(crate) mod owner;

#[path = "runner.rs"]
pub(crate) mod runner;

#[path = "execution.rs"]
pub(crate) mod execution;
