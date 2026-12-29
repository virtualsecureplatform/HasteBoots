//! Observations from a single verifier invocation. Requests can include repeated
//! inputs. They are neither independence certificates nor compiler round counts.

#[path = "digests.rs"]
mod digests;
pub(super) use digests::preprocess::{Prepared, Preprocessing};
#[path = "links.rs"]
mod links;
#[path = "messages.rs"]
mod messages;
pub(super) use messages::public::resolve;

use helper::classical_transcript::audit::{self, ReaderEvent, ResourceEvent};
use std::{
    collections::BTreeMap,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Request {
    Field { coefficients: u64, degree: u64 },
    Bytes(u64),
    Checkpoint,
    Receipt,
}

fn take_u64(input: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(input.split_off(..8)?.try_into().ok()?))
}

fn part<'a>(input: &mut &'a [u8]) -> Option<&'a [u8]> {
    let len = usize::try_from(take_u64(input)?).ok()?;
    input.split_off(..len)
}

// Borrow the header fields for this reader only.
fn request(mut input: &[u8]) -> Option<(Request, &[u8], links::Prefix<'_>)> {
    let mut prefix = links::Prefix::default();
    if input.starts_with(b"HasteBoots consumed field bytes v1") {
        return Some((Request::Receipt, &[], prefix));
    }
    let mut degree = 1;
    while !input.is_empty() {
        let tag = *input.split_off_first()?;
        let label = part(&mut input)?;
        let mut message = part(&mut input)?;
        prefix.frame(tag, label, message);
        if input.is_empty() {
            let kind = match tag {
                2 if message.len() == 8 => Request::Bytes(take_u64(&mut message)?),
                4 if message.len() == 24 => Request::Field {
                    coefficients: take_u64(&mut &message[16..])?,
                    degree,
                },
                8 if message.is_empty() => Request::Checkpoint,
                _ => return None,
            };
            return Some((kind, label, prefix));
        }
        if tag == 1 && label == b"field challenge kind" {
            degree = 1;
        }
        if tag == 1 && label == b"extension basis" {
            degree = take_u64(&mut message)?;
        }
    }
    None
}

#[derive(Default)]
struct Counts {
    journal: Option<Vec<(u8, u64, Vec<u8>)>>,
    links: links::Links,
    queries: digests::Queries,
    max_input: usize,
    calls: BTreeMap<(Request, String), usize>,
    // Store only the request shape and public protocol label.
    ordered: Vec<(Request, String)>,
    coefficients: u128,
    candidates: u128,
    max_tries: u128,
    xof_bytes: u128,
    // Number of completed draws at each sampler rejection.
    rejected_reciprocals: Vec<usize>,
    max_field_candidates: u128,
}

impl Counts {
    fn match_order(&self, expected: &[Draw]) -> usize {
        let mut draws = self.ordered.iter().peekable();
        let mut extra = 0;
        for (i, request) in expected.iter().enumerate() {
            assert_eq!(draws.next(), Some(request), "verifier request {i}");
            if request.1 == RECIPROCAL {
                while draws.peek().copied() == Some(request) {
                    assert_eq!(
                        self.rejected_reciprocals.get(extra),
                        Some(&(i + extra + 1)),
                        "lookup retries at verifier request {i}"
                    );
                    draws.next();
                    extra += 1;
                }
            }
        }
        assert!(
            draws.next().is_none(),
            "unexpected additional verifier draw"
        );
        assert_eq!(extra, self.rejected_reciprocals.len(), "lookup retries");
        extra
    }
}

// The hash observer is process-wide, including in parallel unit tests.
#[cfg(test)]
static TEST_SCOPE: Mutex<()> = Mutex::new(());

pub(super) struct VerifierAudit {
    transcript: audit::ObservationGuard,
    hashes: pcs::utils::hash::audit::ObservationGuard,
    counts: Arc<Mutex<Counts>>,
    hash_calls: Arc<AtomicU64>,
    shake: Arc<Mutex<digests::Digests>>,
}

impl VerifierAudit {
    pub(super) fn start(track: bool) -> Self {
        let export_journal = std::env::var_os("HAYATE_AUDIT_EXECUTION").is_some();
        assert!(
            !export_journal || track,
            "execution export requires the tracked verifier"
        );
        let counts = Arc::new(Mutex::new(Counts {
            journal: export_journal.then(Vec::new),
            links: links::Links::with_history(track),
            ..Counts::default()
        }));
        let requests = Arc::clone(&counts);
        let resources = Arc::clone(&counts);
        let transcript = audit::observe_with_reader_events(
            move |event| {
                let mut counts = resources.lock().unwrap();
                match event {
                    ResourceEvent::FieldSampling {
                        values,
                        candidates,
                        max_candidates_per_value,
                        ..
                    } => {
                        counts.coefficients += values;
                        counts.candidates += candidates;
                        counts.max_field_candidates = counts.max_field_candidates.max(candidates);
                        counts.max_tries = counts.max_tries.max(max_candidates_per_value);
                    }
                    ResourceEvent::XofOutput { bytes, .. } => counts.xof_bytes += bytes,
                    ResourceEvent::LookupReciprocalRejected => {
                        let pos = counts.ordered.len();
                        counts.rejected_reciprocals.push(pos);
                    }
                    _ => {}
                }
            },
            move |event| {
                let mut counts = requests.lock().unwrap();
                match event {
                    ReaderEvent::Start { reader, input } => {
                        let (kind, label, prefix) =
                            request(input).expect("unrecognized framed verifier query");
                        counts.queries.start(reader, label, prefix.round_root);
                        counts.max_input = counts.max_input.max(input.len());
                        counts.links.record(reader, input, prefix, &kind, label);
                        if let Some(calls) = &mut counts.journal {
                            let (tag, length) = match kind {
                                Request::Field {
                                    coefficients,
                                    degree,
                                } => (u8::try_from(degree).expect("field degree"), coefficients),
                                Request::Bytes(n) => (0, n),
                                Request::Receipt => (254, 0),
                                Request::Checkpoint => (255, 0),
                            };
                            calls.push((tag, length, label.to_vec()));
                        }
                        let key = (kind, String::from_utf8_lossy(label).into_owned());
                        if matches!(key.0, Request::Field { .. } | Request::Bytes(_)) {
                            counts.ordered.push(key.clone());
                        }
                        *counts.calls.entry(key).or_default() += 1;
                    }
                    ReaderEvent::Output {
                        reader,
                        offset,
                        bytes,
                    } => {
                        counts.links.output(reader, offset, bytes);
                        counts.queries.output(reader, offset, bytes);
                    }
                }
            },
        )
        .expect("exclusive transcript observer");
        let hash_calls = Arc::new(AtomicU64::new(0));
        let calls = Arc::clone(&hash_calls);
        let shake = Arc::new(Mutex::new(digests::Digests::default()));
        let log = Arc::clone(&shake);
        let count = move |_| {
            calls.fetch_add(1, Ordering::Relaxed);
        };
        let hashes = if track {
            pcs::utils::hash::audit::observe_with_shake_inputs(count, move |input, output| {
                log.lock().unwrap().record(input, output)
            })
        } else {
            pcs::utils::hash::audit::observe(count)
        }
        .expect("exclusive PCS hash observer");
        Self {
            transcript,
            hashes,
            counts,
            hash_calls,
            shake,
        }
    }

    /// Check all challenges and type declarations in the unmasked, no-PoW
    /// batch. The reported draw count excludes zero-length declarations.
    pub(super) fn check_schedule(
        &self,
        prefix: bool,
        gates: usize,
        degree: usize,
        queries: &[usize],
    ) {
        let counts = self.counts.lock().unwrap();
        let expected = verifier_draws(prefix, gates, degree, queries);
        let extra = counts.match_order(&expected);
        if let Some(path) = std::env::var_os("HAYATE_AUDIT_PLAN") {
            let plan = std::fs::read_to_string(path).expect("read the Lean verifier request plan");
            assert!(
                check_plan(&expected, &plan),
                "Lean verifier request plan mismatch"
            );
            eprintln!("audit matched Lean plan entries={}", expected.len());
        }
        counts.links.check();
        counts
            .links
            .messages()
            .check(&counts.ordered, prefix, gates, degree);
        assert!(expected.iter().all(|(draw, _)| match draw {
            Request::Field { coefficients, .. } => *coefficients <= 548,
            Request::Bytes(n) => *n <= 576 * 8,
            _ => false,
        }));
        eprintln!(
            "audit largest_field_tape_words={} field_prefix_exhausted={}",
            counts.max_field_candidates,
            counts.max_field_candidates > 576
        );
        eprintln!(
            "audit checked ordered verifier requests={} reciprocal_retries={extra}",
            expected
                .iter()
                .filter(|(kind, _)| !matches!(
                    kind,
                    Request::Field {
                        coefficients: 0,
                        ..
                    }
                ))
                .count()
        );
    }

    pub(super) fn check_shake<
        E: algebra::AbstractExtensionField<algebra::Goldilocks> + serde::Serialize,
    >(
        &self,
        bundle: &digests::Bundle<E>,
        expected: &impl serde::Serialize,
        prefix: bool,
        statements: &[snarks::packed_pbs::Statement<'_, algebra::Goldilocks>],
        prepared: Option<&Prepared>,
    ) {
        let counts = self.counts.lock().unwrap();
        let calls = self.hash_calls.load(Ordering::Relaxed) as usize;
        let readers: usize = counts.calls.values().sum();
        let shake = self.shake.lock().unwrap();
        assert_eq!(calls, shake.calls, "missing SHAKE input");
        let (id, profile, header) = counts.links.trusted();
        let opened = shake.check(&counts.queries, bundle, (id, profile));
        assert!(
            opened.matrices(counts.links.messages().matrix_contexts()),
            "deferred matrix parameter mismatch"
        );
        assert!(
            opened.matches(&counts.links.messages().instances),
            "opening commitment or physical row mismatch"
        );
        assert!(
            opened.lookup_roots(counts.links.messages(), E::D),
            "lookup slots and opening commitments disagree"
        );
        let setup = bincode::serde::encode_to_vec(expected, bincode::config::standard()).unwrap();
        let messages = counts.links.messages();
        messages
            .public
            .check(
                E::D,
                prefix,
                statements,
                &setup,
                id,
                &messages.instances,
                |ctx, i| opened.matrix(ctx, i),
            )
            .expect("public statements, key roots or handoff disagree");
        eprintln!(
            "audit checked parent statements={} and both Mult-GKR proofs",
            statements.len()
        );
        assert_eq!(
            prepared.is_some(),
            E::D == 6,
            "missing PQ128 preprocessing audit"
        );
        let (setup_calls, charged, params) = prepared.map_or((0, 0, 0), |keys| {
            keys.check(&opened, &messages.instances, prefix, statements.len())
        });
        let total = readers + calls + setup_calls;
        let budget = readers + calls + charged;
        assert!(
            budget <= 1usize << 40,
            "verifier call budget including setup"
        );
        let public = std::env::var_os("HAYATE_AUDIT_PUBLIC");
        let execution = std::env::var_os("HAYATE_AUDIT_EXECUTION");
        if public.is_some() || execution.is_some() {
            use std::io::Write;
            assert_eq!(E::D, 6, "the Lean statement reader expects --pq128");
            let fixture = messages.public.fixture(
                prefix,
                statements,
                &setup,
                (id, header),
                &messages.instances,
                &counts.rejected_reciprocals,
            );
            if let Some(path) = public {
                std::fs::File::create_new(path)
                    .expect("HAYATE_AUDIT_PUBLIC must name a new file")
                    .write_all(&fixture)
                    .expect("write public audit fixture");
            }
            if let Some(path) = execution {
                let journal = counts.journal.as_ref().expect("missing reader journal");
                assert_eq!(journal.len(), readers);
                let bytes = bincode::serde::encode_to_vec(
                    (
                        b"HayateRun1",
                        &fixture,
                        journal,
                        params,
                        setup_calls - params,
                        calls,
                    ),
                    bincode::config::standard(),
                )
                .expect("serialize verifier journal");
                std::fs::File::create_new(path)
                    .expect("HAYATE_AUDIT_EXECUTION must name a new file")
                    .write_all(&bytes)
                    .expect("write verifier journal");
            }
        }
        eprintln!(
            "audit observed_calls={} max_transcript_bytes={} including_setup={total} charged={budget}",
            readers + calls,
            counts.max_input
        );
    }

    pub(super) fn export_wires(
        &self,
        program: &snarks::packed_pbs::canonical::classical::WiredProgram<algebra::Goldilocks>,
        outputs: &[(Vec<algebra::Goldilocks>, algebra::Goldilocks)],
    ) {
        let Some(execution) = std::env::var_os("HAYATE_AUDIT_EXECUTION") else {
            return;
        };
        use std::io::Write;

        let path = std::path::PathBuf::from(execution);
        let mut wire_name = path.as_os_str().to_os_string();
        wire_name.push(".wires");
        let body = bincode::serde::encode_to_vec((program, outputs), bincode::config::standard())
            .expect("serialize actual public circuit and intermediate outputs");
        let bytes = bincode::serde::encode_to_vec(
            (program.inputs.len(), program.outputs.len(), body),
            bincode::config::standard(),
        )
        .expect("serialize wired journal");
        std::fs::File::create_new(wire_name)
            .expect("wired journal must name a new file")
            .write_all(&bytes)
            .expect("write wired journal");
    }

    pub(super) fn report(self) {
        drop((self.transcript, self.hashes));
        let counts = self.counts.lock().unwrap();
        let mut fields = 0;
        let mut bytes = 0;
        let mut coefficients = 0u128;
        for ((request, label), n) in &counts.calls {
            match request {
                Request::Field {
                    coefficients: count,
                    ..
                } => {
                    fields += n;
                    coefficients += u128::from(*count) * (*n as u128);
                }
                Request::Bytes(_) => bytes += n,
                _ => {}
            }
            eprintln!("audit {n} x {request:?} {label:?}");
        }
        assert_eq!(coefficients, counts.coefficients);
        eprintln!(
            "audit verifier readers={} field_requests={fields} byte_requests={bytes} coefficients={} candidates={} max_tries={} xof_bytes={} observed_pcs_hashes={}",
            counts.calls.values().sum::<usize>(),
            counts.coefficients,
            counts.candidates,
            counts.max_tries,
            counts.xof_bytes,
            self.hash_calls.load(Ordering::Relaxed)
        );
    }
}

// The optional plan exported by FormalProof4FHE uses degree zero for
// byte reads. It includes the four empty typed declarations. Rejected
// reciprocal attempts are checked separately at their exact positions.
fn check_plan(expected: &[Draw], encoded: &str) -> bool {
    let mut lines = encoded.lines();
    for (kind, name) in expected {
        let (d, n) = match kind {
            Request::Bytes(n) => (0, *n),
            Request::Field {
                coefficients,
                degree,
            } => (*degree, *coefficients),
            _ => return false,
        };
        if lines.next() != Some(format!("{d} {n} {name}").as_str()) {
            return false;
        }
    }
    lines.next().is_none()
}

fn opening_draws(
    prefix: bool,
    gates: usize,
    degree: usize,
    queries: &[usize],
) -> Vec<(Request, String)> {
    let rows = (if prefix { 60 } else { 66 }) * gates + 96;
    let scalar = |label: &str| {
        (
            Request::Field {
                coefficients: degree as u64,
                degree: degree as u64,
            },
            label.to_owned(),
        )
    };
    let mut out = Vec::with_capacity(rows + 72);
    for lifted in [true, false] {
        out.push(scalar("WHIR deferred batch gamma v1"));
        let (rho, variables, folds): (_, _, &[usize]) = if lifted {
            ("LiftWHIR sparse BatchFold row v1", 18, &[0, 4, 4, 4])
        } else {
            ("WHIR plain sparse BatchFold table v1", 11, &[0, 3, 2])
        };
        out.push(scalar(rho));
        out.extend(std::iter::repeat_n(
            scalar("LiftWHIR sparse BatchFold variable v1"),
            variables,
        ));
        if lifted {
            out.push(scalar("LiftWHIR batch DEEP alpha"));
            out.push(scalar("LiftWHIR batch DEEP alpha round 2"));
            out.extend(std::iter::repeat_n(
                scalar("LiftWHIR multi-root row fold r"),
                rows,
            ));
            out.push(scalar("LiftWHIR DEEP batch gamma"));
            out.push(scalar("LiftWHIR DEEP batch gamma round 2"));
        } else {
            out.push(scalar("WHIR shared multi-root eta v1"));
        }
        for (round, &k) in folds.iter().enumerate() {
            out.extend(std::iter::repeat_n(scalar("WHIR sumcheck alpha v1"), k));
            if round + 1 < folds.len() {
                out.push(scalar("WHIR ood point v1"));
            }
            out.push((
                Request::Bytes((queries[round] * 8) as u64),
                "WHIR coset queries v1".to_owned(),
            ));
            if round + 1 < folds.len() {
                out.push(scalar("WHIR shift gamma v1"));
            }
        }
    }
    out
}

type Draw = (Request, String);
const RECIPROCAL: &str = "extension tuple reciprocal challenge";

fn prime(n: usize, label: &str) -> Draw {
    (
        Request::Field {
            coefficients: n as u64,
            degree: 1,
        },
        label.to_owned(),
    )
}

fn packed_zero(out: &mut Vec<Draw>, width: usize, variables: usize) {
    out.push(prime(
        width * (variables - 1),
        "packed zero atomic equality v4",
    ));
    out.push(prime(
        width * (width + 1),
        "packed zero atomic first coins v4",
    ));
    out.extend(std::iter::repeat_n(
        prime(width, "packed independent challenges"),
        variables - 1,
    ));
}

fn mult_gkr(out: &mut Vec<Draw>, degree: usize, jobs: usize, height: usize) {
    let sample = |label: &str| {
        (
            Request::Field {
                coefficients: degree as u64,
                degree: degree as u64,
            },
            label.to_owned(),
        )
    };
    for _ in 0..jobs {
        out.push(sample("extension tuple hash challenge"));
        out.push(sample(RECIPROCAL));
    }
    out.push(sample("Mult-GKR layer fold mu"));
    for layer in 1..height {
        out.push(sample("Mult-GKR layer batch alpha"));
        out.extend(std::iter::repeat_n(sample("Mult-GKR sumcheck rho"), layer));
        out.push(sample("Mult-GKR layer fold mu"));
    }
}

// Compare request order as well as sizes. Both batch layouts use the
// round-outer main GKR. The extra gate bits increase its layer count.
fn verifier_draws(prefix: bool, gates: usize, degree: usize, queries: &[usize]) -> Vec<Draw> {
    let (width, taus) = match degree {
        6 => (8usize, 6),
        4 => (4usize, 3),
        _ => unreachable!(),
    };
    let lane_bits = width.ilog2() as usize;
    let gate_bits = gates.next_power_of_two().ilog2() as usize;
    let pcs = opening_draws(prefix, gates, degree, queries);
    let (main, switching) = pcs.split_at(pcs.len() - 26);
    let seed = (Request::Bytes(64), "classical child seed".to_owned());
    let finish = (Request::Bytes(64), "classical child finish".to_owned());
    let identity = (
        Request::Field {
            coefficients: 0,
            degree: degree as u64,
        },
        "typed extension identity".to_owned(),
    );
    let mut out = Vec::new();
    for (role_bits, jobs, tau_label, opening) in [
        (21, 18, "HasteBoots Role-0 shared-key fold taus v16", main),
        (11, 13, "HasteBoots shared-key fold taus v16", switching),
    ] {
        let vars = role_bits - lane_bits;
        if role_bits == 11 {
            out.extend(std::iter::repeat_n(
                prime(width, "canonical key-switch virtual input challenges v16"),
                gates * vars,
            ));
        }
        if gates > 1 {
            out.push(prime(taus, tau_label));
        }
        for _ in 0..if gates > 1 { taus } else { 1 } {
            packed_zero(&mut out, width, vars);
        }
        out.push(seed.clone());
        out.push(identity.clone());
        mult_gkr(&mut out, degree, jobs, role_bits + gate_bits);
        out.push(finish.clone());
        if role_bits == 11 {
            for _ in 0..gates {
                packed_zero(&mut out, width, vars);
            }
        } else if prefix {
            packed_zero(&mut out, width, vars + gate_bits);
            out.extend(std::iter::repeat_n(
                prime(width, "HasteBoots v17 final_acc poly q"),
                10 - lane_bits,
            ));
            out.push(prime(width, "HasteBoots v17 final_acc half q"));
        } else {
            for _ in 0..gates {
                out.extend(std::iter::repeat_n(
                    prime(width, "accumulator independent lane challenges"),
                    vars,
                ));
                packed_zero(&mut out, width, vars);
            }
        }
        out.push(seed.clone());
        out.push(identity.clone());
        out.extend_from_slice(opening);
        out.push(finish.clone());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use algebra::{Goldilocks, GoldilocksExtension6};
    use helper::classical_transcript::ClassicalTranscript;

    #[test]
    fn verifier_counts_include_atomic_and_child_requests() {
        let queries = &[254, 254, 140, 94];
        assert_eq!(verifier_draws(true, 1, 6, queries).len(), 697 + 4);
        assert_eq!(verifier_draws(false, 1, 6, queries).len(), 713 + 4);
        assert_eq!(verifier_draws(true, 2, 6, queries).len(), 953 + 4);
        assert_eq!(verifier_draws(false, 2, 6, queries).len(), 1011 + 4);
        for (gates, main, switching) in [(1, 21, 11), (2, 22, 12), (3, 23, 13), (1024, 31, 21)] {
            let calls = verifier_draws(true, gates, 6, queries);
            let matching = |name: &str| calls.iter().filter(|(_, label)| *label == name).count();
            assert_eq!(matching("Mult-GKR layer fold mu"), main + switching);
            assert_eq!(matching("Mult-GKR layer batch alpha"), main + switching - 2);
            assert_eq!(
                matching("Mult-GKR sumcheck rho"),
                (main * (main - 1) + switching * (switching - 1)) / 2
            );
            assert_eq!(matching(RECIPROCAL), 31);
            assert_eq!(matching("typed extension identity"), 4);
            assert_eq!(matching("classical child seed"), 4);
            assert_eq!(matching("classical child finish"), 4);
        }
    }

    #[test]
    fn opening_counts_match_hayate_stage() {
        for gates in [1, 2, 3, 16, 1024] {
            for (prefix, per_gate) in [(false, 66), (true, 60)] {
                let calls = opening_draws(prefix, gates, 6, &[254, 254, 140, 94]);
                let main = per_gate * gates + 96 + 46;
                assert_eq!(calls.len(), main + 26);
                assert_eq!(calls[main].1, "WHIR deferred batch gamma v1");
                let bytes = calls
                    .iter()
                    .filter_map(|(r, _)| match r {
                        Request::Bytes(n) => Some(n / 8),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(bytes, [254, 254, 140, 94, 254, 254, 140]);
            }
        }
    }

    fn with_retries() -> (Vec<Draw>, Counts) {
        let expected = verifier_draws(true, 2, 6, &[254, 254, 140, 94]);
        let mut ordered = expected.clone();
        let slot = ordered.iter().position(|d| d.1 == RECIPROCAL).unwrap();
        ordered.insert(slot, expected[slot].clone());
        ordered.insert(slot, expected[slot].clone());
        let observed = Counts {
            ordered,
            rejected_reciprocals: vec![slot + 1, slot + 2],
            ..Counts::default()
        };
        (expected, observed)
    }

    #[test]
    fn repeated_reciprocals_preserve_the_remaining_schedule() {
        let (expected, observed) = with_retries();
        assert_eq!(observed.match_order(&expected), 2);
    }

    #[test]
    #[should_panic(expected = "lookup retries")]
    fn retries_must_be_reported_by_the_sampler() {
        let (expected, mut observed) = with_retries();
        observed.rejected_reciprocals.pop();
        observed.match_order(&expected);
    }

    #[test]
    #[should_panic(expected = "lookup retries")]
    fn retry_count_cannot_hide_an_event_on_the_wrong_draw() {
        let (expected, mut observed) = with_retries();
        observed.rejected_reciprocals[1] += 1;
        observed.match_order(&expected);
    }

    #[test]
    fn plan_binds_order_width_degree_labels_and_length() {
        let draws = [prime(6, "fold"), (Request::Bytes(8), "query".to_owned())];
        assert!(check_plan(&draws, "1 6 fold\n0 8 query\n"));
        for other in [
            "0 8 query\n1 6 fold\n",
            "1 7 fold\n0 8 query\n",
            "6 6 fold\n0 8 query\n",
            "1 6 fold\n0 8 query2\n",
            "1 6 fold\n",
            "1 6 fold\n0 8 query\n\n",
        ] {
            assert!(!check_plan(&draws, other));
        }
    }

    #[test]
    #[should_panic(expected = "verifier request")]
    fn a_resampled_compression_challenge_is_not_a_reciprocal_retry() {
        let (expected, mut observed) = with_retries();
        let slot = expected.iter().position(|d| d.1 == RECIPROCAL).unwrap();
        observed.ordered[slot] = expected[slot - 1].clone();
        observed.match_order(&expected);
    }

    #[test]
    fn recognizes_extension_and_base_requests() {
        let _scope = super::TEST_SCOPE.lock().unwrap();
        let audit = VerifierAudit::start(true);
        let mut transcript = ClassicalTranscript::new(b"test", &[0; 64]);
        transcript.append_bytes(b"typed request kind", b"vector");
        transcript
            .challenge_extension::<Goldilocks, GoldilocksExtension6>(b"x", 2)
            .unwrap();
        transcript.append_bytes(b"typed request kind", b"vector");
        transcript.challenge_prime::<Goldilocks>(b"tau", 6);
        transcript.challenge_bytes(b"positions", &mut [0; 24]);
        let counts = audit.counts.lock().unwrap();
        let expected = [
            (
                Request::Field {
                    coefficients: 12,
                    degree: 6,
                },
                "x",
            ),
            (
                Request::Field {
                    coefficients: 6,
                    degree: 1,
                },
                "tau",
            ),
            (Request::Bytes(24), "positions"),
        ];
        for (kind, label) in expected {
            assert_eq!(counts.calls.get(&(kind, label.to_owned())), Some(&1));
        }
        assert_eq!(counts.coefficients, 18);
        drop(counts);
        audit.report();
    }
}
