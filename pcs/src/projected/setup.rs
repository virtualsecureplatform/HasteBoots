//! Public setup for the two recursive projected profiles.
//!
//! The file is the concatenation of the six row-major weight arrays.
//! It contains no seed, framing, or machine-sized integers. The verifier
//! must obtain it independently of any submitted proof. A well-formed
//! file alone gives no assurance that the weights were sampled honestly.

use super::{F, Field, Setup};
use rand::{TryRngCore, rngs::OsRng};
use std::{
    fs::File,
    io::{self, BufWriter, Read, Write},
    path::Path,
};

// (row length, row count, inverse rate, width, OOD points, draws)
type Geometry = (usize, usize, usize, usize, usize, usize);

pub(super) fn geometry(lift: bool) -> &'static [Geometry] {
    if lift {
        &[
            (262144, 8, 4, 8, 6, 210),
            (16384, 16, 8, 8, 7, 154),
            (1024, 16, 16, 9, 7, 131),
            (128, 8, 32, 9, 6, 121),
        ]
    } else {
        // The first round switches codes without folding. Its sampling
        // budget conservatively includes one fold.
        &[(2048, 1, 4, 8, 4, 210), (256, 8, 8, 9, 6, 155)]
    }
}

fn count(lift: bool) -> usize {
    geometry(lift)
        .iter()
        .map(|&(k, _, b, width, _, _)| k * b * (width - 1))
        .sum()
}

fn sample(
    mut fill: impl FnMut(&mut [u8]) -> io::Result<()>,
    mut out: impl Write,
    mut remaining: usize,
) -> io::Result<()> {
    let mut block = [0u8; 16384];
    while remaining != 0 {
        let words = remaining.min(block.len() / 8);
        let buf = &mut block[..words * 8];
        fill(buf)?;
        for chunk in buf.chunks_exact(8) {
            let word = u64::from_le_bytes(chunk.try_into().unwrap());
            if word < F::MODULUS_VALUE {
                out.write_all(chunk)?;
                remaining -= 1;
            }
        }
    }
    out.flush()
}

pub(crate) fn create(path: &Path) -> io::Result<()> {
    let out = BufWriter::new(File::create_new(path)?);
    sample(
        |buf| OsRng.try_fill_bytes(buf).map_err(io::Error::other),
        out,
        count(false) + count(true),
    )
}

fn checked(mut source: impl Read, words: usize) -> io::Result<Vec<u8>> {
    let mut data = vec![0; words * 8];
    source.read_exact(&mut data)?;
    if source.read(&mut [0])? != 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "trailing setup bytes",
        ));
    }
    if data
        .chunks_exact(8)
        .any(|c| u64::from_le_bytes(c.try_into().unwrap()) >= F::MODULUS_VALUE)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "noncanonical setup weight",
        ));
    }
    Ok(data)
}

pub(super) fn load(lift: bool, path: Option<&Path>) -> io::Result<Setup> {
    let Some(path) = path else {
        return Ok(Setup::new(lift));
    };
    let switching = count(false);
    let data = checked(File::open(path)?, switching + count(true))?;
    let (key, main) = data.split_at(8 * switching);
    let mut words = (if lift { main } else { key }).chunks_exact(8);
    let setup = Setup::build(lift, &mut || {
        F::new(u64::from_le_bytes(
            words.next().unwrap().try_into().unwrap(),
        ))
    });
    assert!(words.next().is_none());
    Ok(setup)
}

// Both projected PBS roles must be derived from the very same file image.
// Keep the standalone single-role loader for the original receipt format.
#[cfg(feature = "projected-pbs")]
pub(super) fn load_pair(path: &Path) -> io::Result<[Setup; 2]> {
    let switching = count(false);
    let data = checked(File::open(path)?, switching + count(true))?;
    let mut words = data.chunks_exact(8);
    let mut next = || {
        F::new(u64::from_le_bytes(
            words.next().unwrap().try_into().unwrap(),
        ))
    };
    let key = Setup::build(false, &mut next);
    let main = Setup::build(true, &mut next);
    assert!(words.next().is_none());
    Ok([key, main])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejection_and_exact_length() {
        let p = F::MODULUS_VALUE;
        let mut raw = [u64::MAX, p, 0, 1, p - 1]
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>();
        let mut result = Vec::new();
        let mut source = raw.as_slice();
        sample(|buf| source.read_exact(buf), &mut result, 3).unwrap();
        assert!(source.is_empty());
        assert_eq!(result, raw.split_off(16));
        assert_eq!(checked(&result[..], 3).unwrap(), result);
        assert!(checked(&result[1..], 3).is_err());
        assert!(checked(&result[..], 2).is_err());
        assert!(checked(&raw[..], 2).is_err());
        let mut empty = io::empty();
        assert!(sample(|buf| empty.read_exact(buf), Vec::new(), 1).is_err());
    }

    #[test]
    fn profile_offsets_match_lean() {
        assert_eq!(count(false), 73728);
        assert_eq!(count(false) + count(true), 8495104);
        let mut ix = 0;
        let setup = Setup::build(false, &mut || {
            let x = F::new(ix);
            ix += 1;
            x
        });
        assert_eq!(ix, 73728);
        let second = &setup.stages[1].plan.weights;
        assert_eq!(second[0].value(), 57344);
        assert_eq!(second.last().unwrap().value(), 73727);
    }
}
