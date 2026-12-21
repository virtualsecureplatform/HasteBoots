//! Immutable inputs of one registered verifier. All field selection,
//! domain binding and dispatch below are part of the extracted kernel.
use super::{
    ChallengeOracle, Domain, ForkFinish, ForkFrames, ForkOracle, LiveXof, Salt, StoredBody,
    WhirColumns, WhirDomain, WhirField, WhirMatrix, WhirMix, WhirReport, WhirScale, WhirWeights,
    body::{self, Body, Scalar},
    whir_respond,
};

pub(crate) struct Record<L> {
    pub(crate) slot: u64,
    pub(crate) salt: Salt,
    pub(crate) output: [u64; 729],
    pub(crate) prefix: Vec<u8>,
    pub(crate) finish: ForkFinish,
    pub(crate) br: Box<[Scalar; 1534]>,
    pub(crate) ks: Box<[Scalar; 255]>,
    pub(crate) claims: [Scalar; 2],
    pub(crate) source: L,
}

/// Reserve the retained prefix plus the verifier's appended frame bytes.
pub(crate) fn prefix_capacity(length: usize) -> Option<usize> {
    length.checked_add(578)
}

/// Heap allocation, the hash implementation and the arithmetic backend
/// stay outside the kernel. No method receives candidate proof data.
pub(crate) trait Context {
    type Columns: WhirColumns;
    type Stream;
    type Oracle: LiveXof<Self::Stream> + ChallengeOracle + ForkOracle;
    type Math: WhirField + WhirScale + WhirDomain + WhirMix + WhirWeights + WhirMatrix;

    fn record(&self) -> &Record<Self::Columns>;
    fn domain(&self, d: Domain) -> Self::Oracle;
    fn arithmetic(&self) -> Self::Math;
    fn descriptor(&self) -> &[u8; 1158];
    fn frames(&self) -> &ForkFrames;
    fn scratch(&self) -> Option<(Box<[Scalar; 32768]>, Box<[Scalar; 32768]>)>;
    fn reserve_prefix(&self, length: usize) -> Option<Vec<u8>>;
}

impl<V: Context> StoredBody for V {
    fn registration(&self) -> (u64, Salt) {
        let row = self.record();
        (row.slot, row.salt)
    }

    fn expected(&self) -> &[u64; 729] {
        &self.record().output
    }

    fn prior(&self) -> &[u8] {
        &self.record().prefix
    }

    fn check(&self, body: &Body) -> Option<WhirReport> {
        let row = self.record();
        let Some((mut aux, mut gate)) = self.scratch() else {
            return None;
        };
        let Some(mut prior) = self.reserve_prefix(row.prefix.len()) else {
            return None;
        };
        prior.extend_from_slice(&row.prefix);
        whir_respond(
            &self.domain(Domain::Online(row.slot, row.salt)),
            &self.arithmetic(),
            self.descriptor(),
            self.frames(),
            prior,
            &row.finish,
            body,
            row.claims[0],
            row.claims[1],
            &row.br,
            &row.ks,
            &row.source,
            &mut aux,
            &mut gate,
        )
    }
}

/// Projection of a typed submission after the prepaid pair check.
pub(crate) trait Typed {
    fn result(&self) -> &[u64; 729];
    fn fields(&self) -> &super::body::Fields;
}

impl<Q: Typed, V: StoredBody> super::InstalledVerifier<Q> for Box<V> {
    fn binding(&self) -> (u64, Salt) {
        self.registration()
    }

    fn accepts(&self, request: &Q) -> bool {
        super::verify_response(&**self, request.result(), request.fields()).is_some()
    }
}

/// Read-only native state for the registered service. Both transports
/// use exactly the same entries, key and packet builder.
pub(crate) trait Registry<P, D> {
    type Job: StoredBody;

    fn packet_for(&self, domain: Domain, pair: &P) -> D;
    fn pair_words(pair: &P) -> &super::Inputs;
    fn entries(&self) -> &[Option<Box<Self::Job>>];
}

/// The carrier supplies only the public statement and typed response.
pub(crate) trait Offer {
    type Request: Typed;

    fn inputs(&self) -> &super::Inputs;
    fn request(&self) -> &Self::Request;
}

impl<P, D, Q: Offer, T: Registry<P, D>> super::Backend<P, D, Q> for T {
    fn packet(&self, domain: Domain, pair: &P) -> D {
        self.packet_for(domain, pair)
    }

    fn matches_pair(&self, pair: &P, request: &Q) -> bool {
        super::same_inputs(T::pair_words(pair), request.inputs())
    }

    fn verify(&self, domain: Domain, _pair: &P, _packet: &D, submission: &Q) -> bool {
        super::verify_installed(domain, self.entries(), submission.request())
    }
}

impl<P, D, T: Registry<P, D>> super::Backend<P, D, super::Submitted<'_>> for T {
    fn packet(&self, domain: Domain, pair: &P) -> D {
        self.packet_for(domain, pair)
    }

    fn matches_pair(&self, pair: &P, request: &super::Submitted<'_>) -> bool {
        super::matches_submitted(T::pair_words(pair), request)
    }

    fn verify(
        &self,
        domain: Domain,
        _pair: &P,
        _packet: &D,
        submission: &super::Submitted<'_>,
    ) -> bool {
        super::verify_installed(domain, self.entries(), submission)
    }
}

/// Canonical claimed PBS result, with the body after the 728 mask words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimedOutput([u64; 729]);

impl ClaimedOutput {
    /// Reject out-of-field values before constructing the verifier statement.
    pub fn new(words: [u64; 729]) -> Option<Self> {
        if super::canonical(&words) {
            Some(Self(words))
        } else {
            None
        }
    }

    /// Return the mask followed by the body.
    pub fn words(&self) -> &[u64; 729] {
        &self.0
    }
}

/// The registered verifier obtains the key and inputs from service state.
pub struct RegisteredRequest<P> {
    /// Output asserted by the sender.
    pub output: ClaimedOutput,
    /// Proof data, excluding the statement.
    pub proof: P,
}

/// Fixed before the first gate message. These values never come from a
/// request and stay private to the installation.
pub(crate) struct VerifierInputs {
    pub(crate) br: Box<[Scalar; 1534]>,
    pub(crate) ks: Box<[Scalar; 255]>,
    pub(crate) claims: [Scalar; 2],
    pub(crate) lin: Scalar,
}

impl<L> Record<L> {
    /// Freeze the registered statement and both short columns together.
    /// The arithmetic backend builds the retained source at inputs.lin.
    pub(crate) fn seal(
        registration: (u64, Salt),
        output: ClaimedOutput,
        prefix: Vec<u8>,
        finish: ForkFinish,
        inputs: VerifierInputs,
        source: L,
    ) -> Self {
        let (slot, salt) = registration;
        Self {
            slot,
            salt,
            output: output.0,
            prefix,
            finish,
            br: inputs.br,
            ks: inputs.ks,
            claims: inputs.claims,
            source,
        }
    }
}

fn singleton(tree: body::Hash) -> body::Descriptor {
    body::Descriptor {
        tree,
        slot: 0,
        count: 1,
    }
}

/// The first three response trees and the replacement gate tree, in wire order.
pub(crate) fn descriptors(finish: &ForkFinish) -> [body::Descriptor; 4] {
    [
        singleton(finish.aux),
        singleton(finish.rotation),
        singleton(finish.switching),
        singleton(finish.gate_c),
    ]
}

/// Response data produced by the completed rounds. Only the installation
/// can supply the statement, the prefix and the four response roots.
pub(crate) struct ClosingProof {
    pub(crate) gates: body::Gate,
    pub(crate) cross: [Scalar; 12],
    pub(crate) root: body::Hash,
    pub(crate) mask: Scalar,
    pub(crate) initial: body::Stage<2>,
    pub(crate) second: body::Stage<3>,
    pub(crate) third: body::Stage<3>,
    pub(crate) terminal: body::Polynomial,
    pub(crate) first_path: body::Base,
    pub(crate) second_path: body::Opening<8>,
    pub(crate) third_path: body::Opening<8>,
    pub(crate) poly: [Scalar; 64],
    pub(crate) nonce: u64,
    pub(crate) opening: body::Opening<2>,
}

impl ClosingProof {
    pub(crate) fn request(
        self,
        finish: &ForkFinish,
        output: ClaimedOutput,
        prefix: Vec<u8>,
    ) -> RegisteredRequest<body::Fields> {
        let proof = super::whir_fields(
            prefix,
            self.gates,
            self.cross,
            descriptors(finish),
            self.root,
            self.mask,
            self.initial,
            self.second,
            self.third,
            self.terminal,
            self.first_path,
            self.second_path,
            self.third_path,
            self.poly,
            self.nonce,
            self.opening,
        );
        RegisteredRequest { output, proof }
    }

    /// Take the public fields from the sealed verifier. Only the prior
    /// bytes need a second allocation. All openings move into the request.
    pub(crate) fn publish<L>(self, verifier: &Record<L>) -> RegisteredRequest<body::Fields> {
        let mut prefix = Vec::with_capacity(verifier.prefix.len());
        prefix.extend_from_slice(&verifier.prefix);
        self.request(&verifier.finish, ClaimedOutput(verifier.output), prefix)
    }
}

/// Two LWE inputs. Layout is left mask, left body, right mask, right body.
#[derive(Clone, Debug)]
pub struct Pair(super::Inputs);

impl Pair {
    /// Require a canonical field representative for each public word.
    pub fn new(words: [u64; 1458]) -> Option<Self> {
        if super::canonical(&words) {
            Some(Self(words))
        } else {
            None
        }
    }

    /// The two 729-word ciphertexts in registration order.
    pub fn words(&self) -> &[u64; 1458] {
        &self.0
    }
}

/// A response to a specific, locally installed job. Neither the assignment
/// nor the verifier is part of the submitted message.
pub struct RegisteredSubmission {
    /// Claimed pair in registration order.
    pub inputs: Pair,
    /// Public output and proof, including the full recorded prefix.
    pub request: RegisteredRequest<body::Fields>,
}

impl Typed for RegisteredRequest<body::Fields> {
    fn result(&self) -> &[u64; 729] {
        self.output.words()
    }

    fn fields(&self) -> &body::Fields {
        &self.proof
    }
}

impl Offer for RegisteredSubmission {
    type Request = RegisteredRequest<body::Fields>;

    fn inputs(&self) -> &super::Inputs {
        self.inputs.words()
    }

    fn request(&self) -> &Self::Request {
        &self.request
    }
}

impl RegisteredSubmission {
    pub(crate) fn decode<S: super::transport::Storage>(
        inputs: [u64; 1458],
        output: [u64; 729],
        bytes: &[u8],
    ) -> Option<Self> {
        let Some(inputs) = Pair::new(inputs) else {
            return None;
        };
        let Some(output) = ClaimedOutput::new(output) else {
            return None;
        };
        let Some(proof) = super::transport::decode_fields::<S>(bytes) else {
            return None;
        };
        Some(Self {
            inputs,
            request: RegisteredRequest { output, proof },
        })
    }
}
