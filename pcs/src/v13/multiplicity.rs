//! Stream masked lookup multiplicities without storing the complete address trace.
use super::{fold::Auxiliary, kernel, veil::ProofCoins};

/// A masked histogram followed by the untouched sampled tail.
pub struct Multiplicity {
    row: Box<Auxiliary>,
    width: usize,
}

impl ProofCoins {
    /// Use the concatenated height of the distinct rotation tables.
    pub fn rotation_multiplicity(&self, width: usize) -> Option<Multiplicity> {
        if width > 6146 {
            return None;
        }
        Some(Multiplicity::new(
            &self.first,
            &self.stages.veil.auxiliary,
            0,
            width,
        ))
    }

    /// Use the concatenated height of the distinct switching tables.
    pub fn switching_multiplicity(&self, width: usize) -> Option<Multiplicity> {
        if width > 767 {
            return None;
        }
        Some(Multiplicity::new(
            &self.second,
            &self.stages.veil.auxiliary,
            21504,
            width,
        ))
    }
}

impl Multiplicity {
    fn new(tail: &Auxiliary, aux: &Auxiliary, offset: usize, width: usize) -> Self {
        let mut row: Box<Auxiliary> = tail
            .as_slice()
            .to_vec()
            .into_boxed_slice()
            .try_into()
            .unwrap();
        kernel::histogram_init(&mut row, aux, offset, width);
        Self { row, width }
    }

    /// Supply one address per active lookup. The address is the distinct
    /// table's base plus the first matching entry index. Repeated requests
    /// for the same table share bins. Any invalid address aborts the row.
    pub fn extend(mut self, bins: &[u16]) -> Option<Self> {
        if kernel::histogram_batch(&mut self.row, self.width, bins) {
            Some(self)
        } else {
            None
        }
    }

    /// Return the masked row after all requests have been counted.
    pub fn finish(self) -> Box<Auxiliary> {
        self.row
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn streamed_multiplicity_preserves_absolute_tail_and_shared_bins() {
        let mut coins = ProofCoins::sample(&mut StdRng::seed_from_u64(589)).unwrap();
        const P: u64 = 18446744069414584321;
        coins.stages.veil.auxiliary[0] = P - 1;
        coins.stages.veil.auxiliary[21504] = P - 1;
        for (off, width, tail, build) in [
            (
                0,
                6146,
                &coins.first,
                ProofCoins::rotation_multiplicity as fn(&ProofCoins, usize) -> Option<Multiplicity>,
            ),
            (
                21504,
                767,
                &coins.second,
                ProofCoins::switching_multiplicity,
            ),
        ] {
            assert!(build(&coins, width + 1).is_none());
            assert!(
                build(&coins, width)
                    .unwrap()
                    .extend(&[0, width as u16])
                    .is_none()
            );
            assert_eq!(
                &build(&coins, 0).unwrap().extend(&[]).unwrap().finish(),
                tail
            );
            let last = (width - 1) as u16;
            let bins = [0, last, 0, 17, 17, 0, last];
            let expected = build(&coins, width)
                .unwrap()
                .extend(&bins)
                .unwrap()
                .finish();
            let mut row = build(&coins, width).unwrap();
            for chunk in bins.chunks(2) {
                row = row.extend(chunk).unwrap();
            }
            let out = row.finish();
            assert_eq!(out, expected);
            for i in 0..width {
                let count = bins.iter().filter(|&&b| b as usize == i).count() as u64;
                assert_eq!(out[i], (coins.stages.veil.auxiliary[off + i] + count) % P);
            }
            assert_eq!(out[0], 2);
            assert_eq!(out[width..], tail[width..]);
        }
    }
}
