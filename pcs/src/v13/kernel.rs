//! Extraction boundary for the registered Protocol 13 service.
//! This module is also compiled as a standalone crate by the Lean check.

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
