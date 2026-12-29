//! Check the stream boundaries and local positions used by HayateChildren.
//! The observer retains four public seeds and finishes until verification ends.
//! Never print these bytes or the contents of a transcript.

#[path = "chronology.rs"]
mod chronology;

use super::Request;

const APPLICATION: &[u8] = b"HasteBoots framed SHAKE256 child v1";
const LOOKUP: &[u8] = b"classical extension lookup child v1";
const OPENING: &[u8] = b"classical deferred multi-stage WHIR child v1";
const SEED: &[u8] = b"classical child seed";
const FINISH: &[u8] = b"classical child finish";
const IDENTITY: &[u8] = b"typed extension identity";

#[derive(Default)]
pub(super) struct Prefix<'a> {
    frames: usize,
    child: bool,
    name: Option<&'a [u8]>,
    parent_seed: Option<&'a [u8]>,
    pub(super) round_root: Option<&'a [u8]>,
    seeds: Vec<&'a [u8]>,
    finishes: Vec<&'a [u8]>,
    draws: usize,
}

impl<'a> Prefix<'a> {
    pub(super) fn frame(&mut self, tag: u8, label: &[u8], message: &'a [u8]) {
        match (self.frames, tag, label) {
            (1, 0, b"application") => self.child = message == APPLICATION,
            (3, 1, b"child label") => self.name = Some(message),
            (5, 1, b"parent seed") => self.parent_seed = Some(message),
            (_, 1, b"WHIR round root v1") => self.round_root = Some(message),
            (_, 3, SEED) => self.seeds.push(message),
            (_, 7, _) => self.finishes.push(message),
            (_, 4, name) if name != IDENTITY => self.draws += 1,
            (_, 2, name) if name != SEED && name != FINISH => self.draws += 1,
            _ => {}
        }
        self.frames += 1;
    }
}

#[derive(Default)]
pub(super) struct Links {
    history: Option<chronology::History>,
    pending: Option<(u64, bool)>,
    seeds: Vec<[u8; 64]>,
    finishes: Vec<[u8; 64]>,
    parent_pos: usize,
    child_pos: usize,
    identities: usize,
    invalid: bool,
}

impl Links {
    pub(super) fn with_history(track: bool) -> Self {
        Self {
            history: track.then(chronology::History::default),
            ..Self::default()
        }
    }

    pub(super) fn record(
        &mut self,
        reader: u64,
        input: &[u8],
        prefix: Prefix<'_>,
        kind: &Request,
        label: &[u8],
    ) {
        if let Some(history) = &mut self.history {
            history
                .start(reader, input, prefix.child, kind, label)
                .expect("inconsistent transcript prefix or field receipt");
        }
        self.start(reader, prefix, kind, label);
    }

    pub(super) fn start(&mut self, reader: u64, prefix: Prefix<'_>, kind: &Request, label: &[u8]) {
        if matches!(kind, Request::Receipt | Request::Checkpoint) {
            return;
        }
        let s = self.seeds.len();
        let f = self.finishes.len();
        let pending = self.pending.is_some();
        self.invalid |= pending;
        let seed = label == SEED;
        let finish = label == FINISH;
        let identity = label == IDENTITY;
        if prefix.child {
            let expected = if f % 2 == 0 { LOOKUP } else { OPENING };
            self.invalid |= s != f + 1
                || prefix.name != Some(expected)
                || prefix.parent_seed != self.seeds.get(f).map(|x| x.as_slice())
                || seed
                || !prefix.seeds.is_empty()
                || !prefix.finishes.is_empty();
            if identity {
                self.invalid |= self.identities != f
                    || self.child_pos != 0
                    || !matches!(
                        kind,
                        Request::Field {
                            coefficients: 0,
                            ..
                        }
                    );
                self.identities += 1;
            } else if !finish {
                self.invalid |= self.identities != f + 1;
                self.child_pos += 1;
            }
            self.invalid |= self.child_pos != prefix.draws;
        } else {
            self.invalid |= s != f
                || finish
                || identity
                || !prefix
                    .seeds
                    .iter()
                    .copied()
                    .eq(self.seeds.iter().map(|x| x.as_slice()))
                || !prefix
                    .finishes
                    .iter()
                    .copied()
                    .eq(self.finishes.iter().map(|x| x.as_slice()));
            self.parent_pos += usize::from(!seed);
            self.invalid |= self.parent_pos != prefix.draws;
        }
        if seed || finish {
            self.invalid |= !matches!(kind, Request::Bytes(64));
            self.pending = Some((reader, seed));
        }
    }

    pub(super) fn output(&mut self, reader: u64, offset: u128, bytes: &[u8]) {
        if let Some(history) = &mut self.history {
            history
                .output(reader, offset, bytes)
                .expect("inconsistent transcript response");
        }
        let Some((id, seed)) = self.pending else {
            return;
        };
        if reader != id {
            return;
        }
        self.pending = None;
        self.invalid |= offset != 0;
        let Ok(digest) = <[u8; 64]>::try_from(bytes) else {
            self.invalid = true;
            return;
        };
        if seed {
            self.seeds.push(digest);
            self.child_pos = 0;
        } else {
            self.finishes.push(digest);
        }
    }

    pub(super) fn trusted(&self) -> (&[u8; 64], &[u8], &[u8]) {
        self.history.as_ref().expect("untracked stream").trusted()
    }

    pub(super) fn messages(&self) -> &super::messages::Messages {
        &self.history.as_ref().expect("untracked stream").messages
    }

    pub(super) fn check(&self) {
        assert!(
            !self.invalid,
            "transcript stream, position, or child binding mismatch"
        );
        if let Some(history) = &self.history {
            history.check();
        }
        assert!(self.pending.is_none());
        assert_eq!(self.identities, 4);
        assert_eq!(self.seeds.len(), 4);
        assert_eq!(self.finishes.len(), 4);
        let repeated = self.seeds[0] == self.seeds[2] || self.seeds[1] == self.seeds[3];
        eprintln!("audit child streams=4 repeated_child_seed={repeated}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::audit::VerifierAudit;
    use algebra::{Goldilocks, GoldilocksExtension6};
    use helper::classical_transcript::ClassicalTranscript;

    #[test]
    fn tracks_resumed_parent_and_reused_child_names() {
        let _scope = crate::audit::TEST_SCOPE.lock().unwrap();
        let guard = VerifierAudit::start(true);
        let mut t = ClassicalTranscript::new(b"test", &[0; 64]);
        for name in [LOOKUP, OPENING, LOOKUP, OPENING] {
            t.append_bytes(b"typed request kind", b"vector");
            t.challenge_prime::<Goldilocks>(b"tau", 6);
            t.with_child(name, b"context", |child| {
                child
                    .challenge_extension::<Goldilocks, GoldilocksExtension6>(IDENTITY, 0)
                    .unwrap();
                child.append_bytes(b"typed request kind", b"scalar");
                child
                    .challenge_extension::<Goldilocks, GoldilocksExtension6>(b"alpha", 1)
                    .unwrap();
                child.challenge_bytes(b"positions", &mut [0; 24]);
            });
        }
        t.append_bytes(b"typed request kind", b"scalar");
        t.challenge_prime::<Goldilocks>(b"after", 1);
        let counts = guard.counts.lock().unwrap();
        counts.links.check();
        assert_eq!(counts.links.parent_pos, 5);
    }

    fn identity(parent_seed: &[u8; 64], name: &[u8], draws: usize) -> bool {
        let mut links = Links::default();
        links.start(1, Prefix::default(), &Request::Bytes(64), SEED);
        links.output(1, 0, &[7; 64]);
        links.start(
            2,
            Prefix {
                child: true,
                name: Some(name),
                parent_seed: Some(parent_seed),
                draws,
                ..Prefix::default()
            },
            &Request::Field {
                coefficients: 0,
                degree: 6,
            },
            IDENTITY,
        );
        !links.invalid
    }

    #[test]
    fn checks_child_seed_name_and_effective_position() {
        assert!(identity(&[7; 64], LOOKUP, 0));
        assert!(!identity(&[8; 64], LOOKUP, 0));
        assert!(!identity(&[7; 64], OPENING, 0));
        assert!(!identity(&[7; 64], LOOKUP, 1));
    }

    #[test]
    fn checks_prior_seed_and_finish_in_parent() {
        let resumed = |seed: u8, finish: u8| {
            let mut links = Links {
                seeds: vec![[3; 64]],
                finishes: vec![[4; 64]],
                ..Links::default()
            };
            links.start(
                1,
                Prefix {
                    seeds: vec![&[seed; 64]],
                    finishes: vec![&[finish; 64]],
                    ..Prefix::default()
                },
                &Request::Bytes(64),
                SEED,
            );
            !links.invalid
        };
        assert!(resumed(3, 4));
        assert!(!resumed(8, 4));
        assert!(!resumed(3, 9));
    }
}
