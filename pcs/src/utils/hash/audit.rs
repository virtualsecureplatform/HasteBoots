//! Optional process-wide observation of 64-byte Hash-trait outputs.
//! SHA-512, SHAKE256-512 and BLAKE3-512 call these hooks.
use super::Digest512;
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicBool, Ordering},
};
type Callback = Arc<dyn Fn(Digest512) + Send + Sync>;
type ShakeCallback = Arc<dyn Fn(&[u8], Digest512) + Send + Sync>;
pub(super) struct State {
    enabled: AtomicBool,
    callback: Callback,
    shake: Option<ShakeCallback>,
}
static ACTIVE: Mutex<Option<Arc<State>>> = Mutex::new(None);
static CAPTURE_SHAKE: AtomicBool = AtomicBool::new(false);

/// Ends an exclusive process-wide output observation scope on drop.
pub struct ObservationGuard(Arc<State>);
impl Drop for ObservationGuard {
    fn drop(&mut self) {
        self.0.enabled.store(false, Ordering::Release);
        let mut active = ACTIVE.lock().unwrap();
        if active
            .as_ref()
            .is_some_and(|state| Arc::ptr_eq(state, &self.0))
        {
            CAPTURE_SHAKE.store(false, Ordering::Release);
            *active = None;
        }
    }
}
/// Observe 64-byte Hash-trait outputs on all workers in this process.
/// Direct primitive calls bypass the observer. Callbacks must not
/// recursively perform observed Hash-trait operations.
pub fn observe(
    callback: impl Fn(Digest512) + Send + Sync + 'static,
) -> Result<ObservationGuard, &'static str> {
    install(Arc::new(callback), None)
}

/// Also observe the exact concatenated input of each SHAKE256-512 call
/// made entirely within this scope. Inputs are borrowed for the callback.
/// This option buffers messages, so use it only for bounded audits.
pub fn observe_with_shake_inputs(
    callback: impl Fn(Digest512) + Send + Sync + 'static,
    shake: impl Fn(&[u8], Digest512) + Send + Sync + 'static,
) -> Result<ObservationGuard, &'static str> {
    install(Arc::new(callback), Some(Arc::new(shake)))
}

fn install(
    callback: Callback,
    shake: Option<ShakeCallback>,
) -> Result<ObservationGuard, &'static str> {
    let mut active = ACTIVE.lock().unwrap();
    if active.is_some() {
        return Err("hash output observer already active");
    }
    let state = Arc::new(State {
        enabled: AtomicBool::new(true),
        callback,
        shake,
    });
    *active = Some(Arc::clone(&state));
    CAPTURE_SHAKE.store(state.shake.is_some(), Ordering::Release);
    Ok(ObservationGuard(state))
}
pub(super) fn record(output: Digest512) {
    let active = ACTIVE.lock().unwrap().clone();
    if let Some(state) = active {
        if state.enabled.load(Ordering::Acquire) {
            (state.callback)(output);
        }
    }
}

/// Keep the observer that saw the first byte. A clone or a new
/// observation scope cannot attach an old prefix to a new input.
#[derive(Clone, Default)]
pub(super) enum ShakeInput {
    #[default]
    Fresh,
    Unobserved,
    Reading(std::sync::Weak<State>, Vec<u8>),
}

impl std::fmt::Debug for ShakeInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ShakeInput")
    }
}

impl ShakeInput {
    pub(super) fn update(&mut self, input: &[u8]) {
        if matches!(self, Self::Fresh) {
            *self = Self::Unobserved;
            if CAPTURE_SHAKE.load(Ordering::Acquire) {
                let active = ACTIVE.lock().unwrap();
                if let Some(state) = active.as_ref().filter(|s| s.shake.is_some()) {
                    *self = Self::Reading(Arc::downgrade(state), Vec::new());
                }
            }
        }
        if let Self::Reading(owner, message) = self {
            if owner.strong_count() == 0 {
                *self = Self::Unobserved;
            } else {
                message.extend_from_slice(input);
            }
        }
    }

    pub(super) fn finish(&mut self, output: Digest512) {
        let input = std::mem::take(self);
        let Some(state) = ACTIVE.lock().unwrap().clone() else {
            return;
        };
        if !state.enabled.load(Ordering::Acquire) {
            return;
        }
        (state.callback)(output);
        if let Some(shake) = &state.shake {
            match input {
                Self::Fresh => shake(&[], output),
                Self::Reading(owner, message)
                    if std::ptr::eq(owner.as_ptr(), Arc::as_ptr(&state)) =>
                {
                    shake(&message, output)
                }
                _ => {}
            }
        }
    }
}
