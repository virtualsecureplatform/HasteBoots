//! Physical representation of the registered verifier's multiplicity proof.
//! Scalar words preserve their raw transcript representation. Validation of
//! the public PBS output follows the separate canonical field convention.

/// Four raw little-endian field representatives.
pub type Scalar = [u64; 4];
/// Degree-two sumcheck coefficients in increasing degree order.
pub type Polynomial = [Scalar; 3];
/// SHAKE256 output in transcript order.
pub type Hash = [u8; 64];

/// Cubic gate sumcheck at dimension eleven.
pub struct Gate {
    /// Initial evaluation.
    pub y: Scalar,
    /// Four coefficients per variable.
    pub polys: [[Scalar; 4]; 11],
    /// Terminal message.
    pub sent: [Scalar; 4],
}

/// One row in a grouped Merkle commitment.
pub struct Descriptor {
    /// Shared root.
    pub tree: Hash,
    /// Position within the group.
    pub slot: u32,
    /// Number of rows in the group.
    pub count: u32,
}

/// Sumcheck messages and commitment for one WHIR round.
pub struct Stage<const K: usize> {
    /// Quadratic sumcheck messages.
    pub checks: [Polynomial; K],
    /// Commitment for the following round.
    pub next_root: Hash,
    /// Out-of-domain evaluation.
    pub ood: Scalar,
    /// Grinding nonce.
    pub nonce: u64,
}

/// Initial opening over the four base rows and mask lanes.
pub struct Base {
    /// Four base-field words per query in each row.
    pub rows: [Vec<[u64; 4]>; 4],
    /// Sixteen base-field mask words per query.
    pub masks: Vec<[u64; 16]>,
    /// Authentication nodes in group order.
    pub paths: Vec<Vec<Hash>>,
    /// Authentication nodes for the mask.
    pub mask_path: Vec<Hash>,
}

/// Extension-field authentication data with a fixed coset width.
pub struct Opening<const WIDTH: usize> {
    /// Blocks in unique query order.
    pub blocks: Vec<[Scalar; WIDTH]>,
    /// Multiproof nodes in verifier traversal order.
    pub path: Vec<Hash>,
}

/// Final polynomial and opening.
pub struct Final {
    /// Coefficients in increasing degree order.
    pub poly: [Scalar; 64],
    /// Final grinding nonce.
    pub nonce: u64,
    /// Opening of the last commitment.
    pub opening: Opening<2>,
}

/// WHIR proof at the registered profile.
pub struct Proof {
    /// First two variables.
    pub initial: Stage<2>,
    /// Second stage.
    pub second: Stage<3>,
    /// Third stage.
    pub third: Stage<3>,
    /// Last quadratic message.
    pub terminal: Polynomial,
    /// Initial base-field openings.
    pub first_path: Base,
    /// Second-stage openings.
    pub second_path: Opening<8>,
    /// Third-stage openings.
    pub third_path: Opening<8>,
    /// Final response.
    pub last: Final,
}

/// Fixed-profile data consumed after the lookup prefix.
pub struct Body {
    /// Gate proof.
    pub gates: Gate,
    /// Cross terms.
    pub cross: [Scalar; 12],
    /// Base commitment layout.
    pub groups: [Descriptor; 4],
    /// Row-major representation flags, one bit per scalar limb.
    pub flags: u16,
    /// Mask commitment.
    pub root: Hash,
    /// Mask evaluation.
    pub mask: Scalar,
    /// WHIR response.
    pub proof: Proof,
}

/// Read a representation flag in row-major order.
pub fn flag(flags: u16, row: usize, limb: usize) -> bool {
    row < 4 && limb < 4 && (flags >> (4 * row + limb)) & 1 != 0
}

/// Variable fields of the registered commitment plan. Empty lookup gaps,
/// the fixed dimensions, gate count, padding and cursor are implicit.
pub struct Fields {
    /// Concatenated header frames in transcript order.
    pub prefix: Vec<u8>,
    /// Multiplicity proof following the header.
    pub body: Body,
}
