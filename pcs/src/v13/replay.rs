//! Canonical lookup replay suffix of the registered transcript.
//! The caller separates the public frames before reading the suffix.

const LABEL: &[u8; 28] = b"HasteBoots v13 lookup replay";
const CHUNK: usize = 65_536;
const HEADER: usize = 1 + 8 + LABEL.len() + 8;

/// Size of WhirHonestNativeFrames.splitBytes after TranscriptFrame.encodeMany.
/// Empty input still carries one labeled frame.
pub fn encoded_len(n: usize) -> Option<usize> {
    n.checked_add(HEADER.checked_mul(1 + n.saturating_sub(1) / CHUNK)?)
}

/// Append directly to the public prefix. Failure leaves the prefix intact.
pub fn append(prefix: &mut Vec<u8>, mut replay: &[u8]) -> Option<()> {
    prefix.try_reserve_exact(encoded_len(replay.len())?).ok()?;
    loop {
        let (part, tail) = replay.split_at(replay.len().min(CHUNK));
        prefix.push(1);
        prefix.extend_from_slice(&(LABEL.len() as u64).to_le_bytes());
        prefix.extend_from_slice(LABEL);
        prefix.extend_from_slice(&(part.len() as u64).to_le_bytes());
        prefix.extend_from_slice(part);
        if tail.is_empty() {
            return Some(());
        }
        replay = tail;
    }
}

/// Validate canonical splits before returning borrowed payload slices.
/// Only the last frame may be short. Only a sole frame may be empty.
pub fn read(bytes: &[u8]) -> Option<impl Iterator<Item = &[u8]> + Clone> {
    if bytes.is_empty() {
        return None;
    }
    let frames = bytes.chunks(CHUNK + HEADER);
    for (i, frame) in frames.clone().enumerate() {
        let (header, data) = frame.split_at_checked(HEADER)?;
        if (i > 0 && data.is_empty())
            || header[0] != 1
            || header[1..9] != (LABEL.len() as u64).to_le_bytes()
            || &header[9..HEADER - 8] != LABEL
            || header[HEADER - 8..] != (data.len() as u64).to_le_bytes()
        {
            return None;
        }
    }
    Some(frames.map(|f| &f[HEADER..]))
}
