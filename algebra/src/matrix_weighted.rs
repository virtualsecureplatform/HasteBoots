//! Base-field tables and ordered matrix queries for packed sumcheck.
//!
//! Table indices are little endian. Eliminating variable zero applies its
//! matrix first: the weight of index `b` is `M[n-1][b[n-1]] ... M[0][b[0]]`.

use crate::{Field, field::canonicalize_chunk};
use serde::{Deserialize, Serialize};

/// An invalid table, matrix, or query shape.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("invalid matrix-weighted shape: {0}")]
pub struct ShapeError(pub &'static str);

/// A vector-valued Boolean table, with consecutive lanes at each Boolean index.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PackedTable<F> {
    num_vars: usize,
    width: usize,
    values: Vec<F>,
}

impl<F: Field> PackedTable<F> {
    /// Construct a table; zero-variable tables represent constant vectors.
    pub fn new(num_vars: usize, width: usize, values: Vec<F>) -> Result<Self, ShapeError> {
        let table = Self {
            num_vars,
            width,
            values,
        };
        table.validate()?;
        Ok(table)
    }

    /// Check dimensions, including after deserialization.
    pub fn validate(&self) -> Result<(), ShapeError> {
        let size = 1usize
            .checked_shl(
                u32::try_from(self.num_vars).map_err(|_| ShapeError("variable count overflow"))?,
            )
            .and_then(|n| n.checked_mul(self.width));
        if self.width == 0 || size != Some(self.values.len()) {
            return Err(ShapeError("table length or width"));
        }
        Ok(())
    }

    /// Number of Boolean variables.
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }
    /// Number of packed lanes.
    pub fn width(&self) -> usize {
        self.width
    }
    /// Flattened, Boolean-index-major values.
    pub fn values(&self) -> &[F] {
        &self.values
    }
    /// Canonicalize all stored field elements in place without reallocating.
    pub fn canonicalize_in_place(&mut self) {
        if self.values.len() >= 16_384 {
            use rayon::prelude::*;
            self.values.par_chunks_mut(4096).for_each(canonicalize_chunk);
        } else {
            canonicalize_chunk(&mut self.values);
        }
    }
    /// Vector at a Boolean index.
    pub fn at(&self, index: usize) -> &[F] {
        &self.values[index * self.width..(index + 1) * self.width]
    }

    /// Return the lane vector when every Boolean cell is equal in the field.
    /// This checks values on demand, including lazy field representatives;
    /// there is no trusted cache flag to invalidate after deserialization.
    pub fn constant_lanes(&self) -> Result<Option<&[F]>, ShapeError> {
        self.validate()?;
        let first = &self.values[..self.width];
        Ok(self
            .values
            .chunks_exact(self.width)
            .all(|v| v == first)
            .then_some(first))
    }

    /// Eliminate the least significant remaining variable.
    pub fn fold(&self, pair: &MatrixPair<F>) -> Result<Self, ShapeError> {
        self.validate()?;
        pair.validate(self.width)?;
        if self.num_vars == 0 {
            return Err(ShapeError("cannot fold a constant"));
        }
        let mut values = vec![F::zero(); self.values.len() / 2];
        if let Some(lanes) = self.constant_lanes()? {
            let mut vector = vec![F::zero(); self.width];
            pair.zero.add_mul(lanes, &mut vector);
            pair.one.add_mul(lanes, &mut vector);
            for out in values.chunks_exact_mut(self.width) {
                out.copy_from_slice(&vector);
            }
            return Self::new(self.num_vars - 1, self.width, values);
        }
        // Half-duplication shortcut (`[A, A]` -> `[fold(A), fold(A)]`): cuts fold work 2x
        // on all 16 `ev_tables[0..2d]` during Hadamard ZeroCheck!
        if self.num_vars >= 2 && self.values.len() >= 4096 {
            let half = self.values.len() / 2;
            if self.values[0] == self.values[half]
                && self.values[half - 1] == self.values[self.values.len() - 1]
                && self.values[..half] == self.values[half..]
            {
                let out_half = values.len() / 2;
                fold_slice_into(self.width, &self.values[..half], pair, &mut values[..out_half]);
                values.copy_within(0..out_half, out_half);
                return Self::new(self.num_vars - 1, self.width, values);
            }
        }
        fold_slice_into(self.width, &self.values, pair, &mut values);
        Self::new(self.num_vars - 1, self.width, values)
    }

    /// Fold an owned table in place with one temporary lane vector. Previously
    /// consumed input pairs can safely be overwritten by their output vector.
    pub fn fold_in_place(&mut self, pair: &MatrixPair<F>) -> Result<(), ShapeError> {
        self.validate()?;
        pair.validate(self.width)?;
        if self.num_vars == 0 {
            return Err(ShapeError("cannot fold a constant"));
        }
        let remaining = self.values.len() / 2;
        if let Some(lanes) = self.constant_lanes()? {
            let mut vector = vec![F::zero(); self.width];
            pair.zero.add_mul(lanes, &mut vector);
            pair.one.add_mul(lanes, &mut vector);
            for out in self.values[..remaining].chunks_exact_mut(self.width) {
                out.copy_from_slice(&vector);
            }
            self.values.truncate(remaining);
            self.num_vars -= 1;
            return Ok(());
        }
        if self.num_vars >= 2 && self.values.len() >= 4096 {
            let half = self.values.len() / 2;
            if self.values[0] == self.values[half]
                && self.values[half - 1] == self.values[self.values.len() - 1]
                && self.values[..half] == self.values[half..]
            {
                let out_half = remaining / 2;
                fold_slice_in_place(self.width, &mut self.values, out_half, pair);
                self.values.copy_within(0..out_half, out_half);
                self.values.truncate(remaining);
                self.num_vars -= 1;
                return Ok(());
            }
        }
        fold_slice_in_place(self.width, &mut self.values, remaining, pair);
        self.values.truncate(remaining);
        self.num_vars -= 1;
        Ok(())
    }

    /// Evaluate an ordered query by folding a raw flattened slice without cloning it.
    pub fn evaluate_slice(
        num_vars: usize,
        width: usize,
        values: &[F],
        query: &[MatrixPair<F>],
    ) -> Result<Vec<F>, ShapeError> {
        let cells = 1usize
            .checked_shl(u32::try_from(num_vars).map_err(|_| ShapeError("variable count overflow"))?)
            .ok_or(ShapeError("variable count overflow"))?;
        if width == 0 || cells.checked_mul(width) != Some(values.len()) {
            return Err(ShapeError("table length mismatch"));
        }
        if query.len() != num_vars {
            return Err(ShapeError("query variable count"));
        }
        if num_vars == 0 {
            return Ok(values.to_vec());
        }
        for pair in query {
            pair.validate(width)?;
        }
        let first = &values[..width];
        if values[values.len() - width..] == *first && values.chunks_exact(width).all(|v| v == first) {
            let mut cur = first.to_vec();
            let mut next = vec![F::zero(); width];
            for pair in query {
                next.fill(F::zero());
                pair.zero.add_mul(&cur, &mut next);
                pair.one.add_mul(&cur, &mut next);
                std::mem::swap(&mut cur, &mut next);
            }
            return Ok(cur);
        }
        // Half-duplication shortcut (`[A, A]`): fold `A` over `query[0..num_vars-1]`,
        // then apply `(pair_top.zero + pair_top.one)` once (cuts work & buffer by 2x).
        if num_vars >= 2 && values.len() >= 4096 {
            let half = values.len() / 2;
            if values[0] == values[half]
                && values[half - 1] == values[values.len() - 1]
                && values[..half] == values[half..]
            {
                let top = &query[num_vars - 1];
                let sub = Self::evaluate_slice(num_vars - 1, width, &values[..half], &query[..num_vars - 1])?;
                let mut out = vec![F::zero(); width];
                top.zero.add_mul(&sub, &mut out);
                top.one.add_mul(&sub, &mut out);
                return Ok(out);
            }
        }
        // Trailing-zero active-prefix fold: skip zero pairs at every round.
        let active_elems = if values.len() >= 4096 {
            values
                .iter()
                .rposition(|v| !v.is_zero())
                .map_or(0, |pos| pos + 1)
        } else {
            values.len()
        };
        if active_elems == 0 {
            return Ok(vec![F::zero(); width]);
        }
        // Zero-intermediate-buffer L1 split-tensor evaluation `sum_{x_hi} R[x_hi] * (sum_{x_lo} L[x_lo] * v[x])`
        // using `F::wide_dot_slice` (eliminates multi-megabyte fold buffer allocations & passes).
        if num_vars >= 10 && width <= 8 {
            return Ok(evaluate_slice_split_tensor(width, &values[..active_elems], query));
        }
        let pair_stride = 2 * width;
        let active_pairs = active_elems.div_ceil(pair_stride);
        let active_src_len = (active_pairs * pair_stride).min(values.len());
        let mut buf = vec![F::zero(); values.len() / 2];
        fold_slice_into(
            width,
            &values[..active_src_len],
            &query[0],
            &mut buf[..active_pairs * width],
        );
        let mut remaining = buf.len();
        let mut active_cells = active_pairs;
        for pair in &query[1..] {
            remaining /= 2;
            let active_next_pairs = active_cells.div_ceil(2);
            let active_next_len = (active_next_pairs * width).min(remaining);
            fold_slice_in_place(width, &mut buf, active_next_len, pair);
            if active_next_len < remaining {
                // Zero-tail entries in `active_next_len..remaining` are already zeroed.
                let old_end = (active_cells * width).min(remaining * 2);
                if old_end > active_next_len {
                    buf[active_next_len..old_end.min(remaining)].fill(F::zero());
                }
            }
            active_cells = active_next_pairs;
        }
        buf.truncate(width);
        Ok(buf)
    }

    /// Evaluate an ordered query by folding in variable order.
    pub fn evaluate(&self, query: &[MatrixPair<F>]) -> Result<Vec<F>, ShapeError> {
        self.validate()?;
        Self::evaluate_slice(self.num_vars, self.width, &self.values, query)
    }

    /// Evaluate multiple ordered queries against a raw packed slice, folding any
    /// shared low-variable prefix only once.
    pub fn evaluate_many_slices(
        num_vars: usize,
        width: usize,
        values: &[F],
        queries: &[&[MatrixPair<F>]],
    ) -> Result<Vec<Vec<F>>, ShapeError> {
        if queries.is_empty() {
            return Ok(Vec::new());
        }
        if queries.len() == 1 {
            return Ok(vec![Self::evaluate_slice(
                num_vars, width, values, queries[0],
            )?]);
        }
        let expected_cells = 1usize
            .checked_shl(num_vars as u32)
            .ok_or(ShapeError("too many variables"))?;
        if width == 0 || values.len() != expected_cells.saturating_mul(width) {
            return Err(ShapeError("invalid packed table length"));
        }
        for q in queries {
            if q.len() != num_vars {
                return Err(ShapeError("query variable count mismatch"));
            }
        }
        let mut common = num_vars;
        for q in &queries[1..] {
            common = common.min(
                queries[0]
                    .iter()
                    .zip(q.iter())
                    .take_while(|(a, b)| a == b)
                    .count(),
            );
        }
        if common == 0 {
            return queries
                .iter()
                .map(|q| Self::evaluate_slice(num_vars, width, values, q))
                .collect();
        }
        // Half-duplication shortcut (`[A, A]`): fold `A` over shared prefix, then apply top pair.
        if num_vars >= 2 && values.len() >= 4096 {
            let half = values.len() / 2;
            if values[..half] == values[half..] {
                let sub_queries: Vec<&[MatrixPair<F>]> =
                    queries.iter().map(|q| &q[..num_vars - 1]).collect();
                let sub_results =
                    Self::evaluate_many_slices(num_vars - 1, width, &values[..half], &sub_queries)?;
                let mut outs = Vec::with_capacity(queries.len());
                for (q, sub) in queries.iter().zip(sub_results) {
                    let top = &q[num_vars - 1];
                    top.validate(width)?;
                    let mut out = vec![F::zero(); width];
                    top.zero.add_mul(&sub, &mut out);
                    top.one.add_mul(&sub, &mut out);
                    outs.push(out);
                }
                return Ok(outs);
            }
        }
        // Trailing-zero active-prefix shortcut across the shared prefix rounds!
        let active_elems = if values.len() >= 4096 {
            values
                .iter()
                .rposition(|v| !v.is_zero())
                .map_or(0, |pos| pos + 1)
        } else {
            values.len()
        };
        if active_elems == 0 {
            for q in queries {
                for pair in *q {
                    pair.validate(width)?;
                }
            }
            return Ok(vec![vec![F::zero(); width]; queries.len()]);
        }
        queries[0][0].validate(width)?;
        let pair_stride = 2 * width;
        let active_pairs = active_elems.div_ceil(pair_stride);
        let active_src_len = (active_pairs * pair_stride).min(values.len());
        let mut buf = vec![F::zero(); values.len() / 2];
        fold_slice_into(
            width,
            &values[..active_src_len],
            &queries[0][0],
            &mut buf[..active_pairs * width],
        );
        let mut remaining = buf.len();
        let mut active_cells = active_pairs;
        for pair in &queries[0][1..common] {
            pair.validate(width)?;
            remaining /= 2;
            let active_next_pairs = active_cells.div_ceil(2);
            let active_next_len = (active_next_pairs * width).min(remaining);
            fold_slice_in_place(width, &mut buf, active_next_len, pair);
            if active_next_len < remaining {
                let old_end = (active_cells * width).min(remaining * 2);
                if old_end > active_next_len {
                    buf[active_next_len..old_end.min(remaining)].fill(F::zero());
                }
            }
            active_cells = active_next_pairs;
        }
        buf.truncate(remaining);
        let rem_vars = num_vars - common;
        queries
            .iter()
            .map(|q| Self::evaluate_slice(rem_vars, width, &buf, &q[common..]))
            .collect()
    }
}

fn build_tensor_matrices<F: Field>(width: usize, pairs: &[MatrixPair<F>]) -> Vec<F> {
    let kk = width * width;
    let total = 1usize << pairs.len();
    let mut mats = vec![F::zero(); total * kk];
    let mut prev = vec![F::zero(); (total / 2).max(1) * kk];
    for i in 0..width {
        mats[i * width + i] = F::one();
    }
    for (bit, pair) in pairs.iter().enumerate() {
        let half = 1usize << bit;
        prev[..half * kk].copy_from_slice(&mats[..half * kk]);
        let m0 = pair.zero.values();
        let m1 = pair.one.values();
        for idx in 0..half {
            let old = &prev[idx * kk..(idx + 1) * kk];
            let (lo_part, hi_part) = mats.split_at_mut(half * kk);
            let out0 = &mut lo_part[idx * kk..(idx + 1) * kk];
            let out1 = &mut hi_part[idx * kk..(idx + 1) * kk];
            for r in 0..width {
                for c in 0..width {
                    let mut acc0 = F::zero();
                    let mut acc1 = F::zero();
                    for s in 0..width {
                        let b_sc = old[s * width + c];
                        acc0 += m0[r * width + s] * b_sc;
                        acc1 += m1[r * width + s] * b_sc;
                    }
                    out0[r * width + c] = acc0;
                    out1[r * width + c] = acc1;
                }
            }
        }
    }
    mats
}

fn evaluate_slice_split_tensor<F: Field>(
    width: usize,
    active_values: &[F],
    query: &[MatrixPair<F>],
) -> Vec<F> {
    let num_vars = query.len();
    let m_lo = (num_vars / 2).min(10);
    let b_lo = 1usize << m_lo;
    let kk = width * width;
    let block_elems = b_lo * width;
    let left_mats = build_tensor_matrices(width, &query[..m_lo]);
    let mut left_rows = vec![vec![F::zero(); block_elems]; width];
    for x_lo in 0..b_lo {
        let mat = &left_mats[x_lo * kk..(x_lo + 1) * kk];
        for r in 0..width {
            left_rows[r][x_lo * width..(x_lo + 1) * width]
                .copy_from_slice(&mat[r * width..(r + 1) * width]);
        }
    }
    let right_mats = build_tensor_matrices(width, &query[m_lo..]);
    let eval_block = |(x_hi, chunk): (usize, &[F])| -> [F; 8] {
        let mut u = [F::zero(); 8];
        for r in 0..width {
            u[r] = F::wide_dot_slice(&left_rows[r][..chunk.len()], chunk);
        }
        let rmat = &right_mats[x_hi * kk..(x_hi + 1) * kk];
        let mut out = [F::zero(); 8];
        for r in 0..width {
            let mut acc = F::zero();
            for c in 0..width {
                acc += rmat[r * width + c] * u[c];
            }
            out[r] = acc;
        }
        out
    };
    let sum_arr = if active_values.len() >= block_elems * 64 {
        use rayon::prelude::*;
        active_values
            .par_chunks(block_elems)
            .enumerate()
            .map(eval_block)
            .reduce(
                || [F::zero(); 8],
                |mut a, b| {
                    for r in 0..width {
                        a[r] += b[r];
                    }
                    a
                },
            )
    } else {
        active_values
            .chunks(block_elems)
            .enumerate()
            .fold([F::zero(); 8], |mut acc, item| {
                let v = eval_block(item);
                for r in 0..width {
                    acc[r] += v[r];
                }
                acc
            })
    };
    sum_arr[..width].to_vec()
}

fn fold_slice_into<F: Field>(width: usize, src: &[F], pair: &MatrixPair<F>, dst: &mut [F]) {
    if let (Some(s0), Some(s1)) = (pair.zero.scalar_multiple(), pair.one.scalar_multiple()) {
        if s0.is_zero() && s1.is_zero() {
            dst.fill(F::zero());
        } else if s0.is_zero() {
            if s1 == F::one() {
                for (idx, out) in dst.chunks_exact_mut(width).enumerate() {
                    out.copy_from_slice(&src[(2 * idx + 1) * width..(2 * idx + 2) * width]);
                }
            } else {
                for (idx, out) in dst.chunks_exact_mut(width).enumerate() {
                    let b = &src[(2 * idx + 1) * width..(2 * idx + 2) * width];
                    for l in 0..width {
                        out[l] = s1 * b[l];
                    }
                }
            }
        } else if s1.is_zero() {
            if s0 == F::one() {
                for (idx, out) in dst.chunks_exact_mut(width).enumerate() {
                    out.copy_from_slice(&src[2 * idx * width..(2 * idx + 1) * width]);
                }
            } else {
                for (idx, out) in dst.chunks_exact_mut(width).enumerate() {
                    let a = &src[2 * idx * width..(2 * idx + 1) * width];
                    for l in 0..width {
                        out[l] = s0 * a[l];
                    }
                }
            }
        } else {
            for (idx, out) in dst.chunks_exact_mut(width).enumerate() {
                let a = &src[2 * idx * width..(2 * idx + 1) * width];
                let b = &src[(2 * idx + 1) * width..(2 * idx + 2) * width];
                for l in 0..width {
                    out[l] = s0 * a[l] + s1 * b[l];
                }
            }
        }
        return;
    }
    if width == 4 {
        let m0 = pair.zero.values();
        let m1 = pair.one.values();
        let do_chunk = |base_idx: usize, dst_chunk: &mut [F]| {
            for (local_idx, out) in dst_chunk.chunks_exact_mut(4).enumerate() {
                let idx = base_idx + local_idx;
                let a = &src[idx * 8..idx * 8 + 4];
                let b = &src[idx * 8 + 4..idx * 8 + 8];
                if a[0].is_zero()
                    && a[1].is_zero()
                    && a[2].is_zero()
                    && a[3].is_zero()
                    && b[0].is_zero()
                    && b[1].is_zero()
                    && b[2].is_zero()
                    && b[3].is_zero()
                {
                    out.fill(F::zero());
                    continue;
                }
                out[0] = F::wide_dot_pair_4(&m0[0..4], a, &m1[0..4], b);
                out[1] = F::wide_dot_pair_4(&m0[4..8], a, &m1[4..8], b);
                out[2] = F::wide_dot_pair_4(&m0[8..12], a, &m1[8..12], b);
                out[3] = F::wide_dot_pair_4(&m0[12..16], a, &m1[12..16], b);
            }
        };
        if dst.len() >= 16_384 {
            use rayon::prelude::*;
            dst.par_chunks_mut(4096)
                .enumerate()
                .for_each(|(c, chunk)| do_chunk(c * 1024, chunk));
        } else {
            do_chunk(0, dst);
        }
        return;
    }
    if width == 8 {
        let m0 = pair.zero.values();
        let m1 = pair.one.values();
        let do_chunk = |base_idx: usize, dst_chunk: &mut [F]| {
            for (local_idx, out) in dst_chunk.chunks_exact_mut(8).enumerate() {
                let idx = base_idx + local_idx;
                let a = &src[idx * 16..idx * 16 + 8];
                let b = &src[idx * 16 + 8..idx * 16 + 16];
                if a.iter().all(|v| v.is_zero()) && b.iter().all(|v| v.is_zero()) {
                    out.fill(F::zero());
                    continue;
                }
                for r in 0..8 {
                    let r0 = &m0[r * 8..r * 8 + 8];
                    let r1 = &m1[r * 8..r * 8 + 8];
                    out[r] = F::wide_dot_pair_8(r0, a, r1, b);
                }
            }
        };
        if dst.len() >= 16_384 {
            use rayon::prelude::*;
            dst.par_chunks_mut(4096)
                .enumerate()
                .for_each(|(c, chunk)| do_chunk(c * 512, chunk));
        } else {
            do_chunk(0, dst);
        }
        return;
    }
    for (index, out) in dst.chunks_exact_mut(width).enumerate() {
        let a = &src[2 * index * width..(2 * index + 1) * width];
        let b = &src[(2 * index + 1) * width..(2 * index + 2) * width];
        pair.zero.add_mul(a, out);
        pair.one.add_mul(b, out);
    }
}

fn fold_slice_in_place<F: Field>(
    width: usize,
    buf: &mut [F],
    remaining: usize,
    pair: &MatrixPair<F>,
) {
    let cells = remaining / width;
    if let (Some(s0), Some(s1)) = (pair.zero.scalar_multiple(), pair.one.scalar_multiple()) {
        for index in 0..cells {
            let base0 = 2 * index * width;
            let base1 = base0 + width;
            let dst = index * width;
            for l in 0..width {
                buf[dst + l] = s0 * buf[base0 + l] + s1 * buf[base1 + l];
            }
        }
        return;
    }
    if width == 4 {
        let m0 = pair.zero.values();
        let m1 = pair.one.values();
        for index in 0..cells {
            let base = index * 8;
            let a = [buf[base], buf[base + 1], buf[base + 2], buf[base + 3]];
            let b = [buf[base + 4], buf[base + 5], buf[base + 6], buf[base + 7]];
            let dst = index * 4;
            if a[0].is_zero()
                && a[1].is_zero()
                && a[2].is_zero()
                && a[3].is_zero()
                && b[0].is_zero()
                && b[1].is_zero()
                && b[2].is_zero()
                && b[3].is_zero()
            {
                buf[dst..dst + 4].fill(F::zero());
                continue;
            }
            buf[dst] = F::wide_dot_pair_4(&m0[0..4], &a, &m1[0..4], &b);
            buf[dst + 1] = F::wide_dot_pair_4(&m0[4..8], &a, &m1[4..8], &b);
            buf[dst + 2] = F::wide_dot_pair_4(&m0[8..12], &a, &m1[8..12], &b);
            buf[dst + 3] = F::wide_dot_pair_4(&m0[12..16], &a, &m1[12..16], &b);
        }
        return;
    }
    if width == 8 {
        let m0 = pair.zero.values();
        let m1 = pair.one.values();
        for index in 0..cells {
            let base = index * 16;
            let mut a = [F::zero(); 8];
            let mut b = [F::zero(); 8];
            a.copy_from_slice(&buf[base..base + 8]);
            b.copy_from_slice(&buf[base + 8..base + 16]);
            let dst = index * 8;
            if a.iter().all(|v| v.is_zero()) && b.iter().all(|v| v.is_zero()) {
                buf[dst..dst + 8].fill(F::zero());
                continue;
            }
            for r in 0..8 {
                let r0 = &m0[r * 8..r * 8 + 8];
                let r1 = &m1[r * 8..r * 8 + 8];
                buf[dst + r] = F::wide_dot_pair_8(r0, &a, r1, &b);
            }
        }
        return;
    }
    let mut vector = vec![F::zero(); width];
    for index in 0..cells {
        vector.fill(F::zero());
        let base0 = 2 * index * width;
        let base1 = base0 + width;
        pair.zero.add_mul(&buf[base0..base1], &mut vector);
        pair.one.add_mul(&buf[base1..base1 + width], &mut vector);
        buf[index * width..(index + 1) * width].copy_from_slice(&vector);
    }
}

/// A square, row-major base-field matrix.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Matrix<F> {
    width: usize,
    values: Vec<F>,
}

impl<F: Field> Matrix<F> {
    /// Construct a square matrix.
    pub fn new(width: usize, values: Vec<F>) -> Result<Self, ShapeError> {
        let matrix = Self { width, values };
        matrix.validate(width)?;
        Ok(matrix)
    }
    /// Identity matrix.
    pub fn identity(width: usize) -> Result<Self, ShapeError> {
        Self::diagonal(width, F::one())
    }
    /// Scalar multiple of the identity, in row-major order.
    pub fn diagonal(width: usize, scalar: F) -> Result<Self, ShapeError> {
        let len = width
            .checked_mul(width)
            .ok_or(ShapeError("matrix overflow"))?;
        let mut values = Vec::with_capacity(len);
        let mut i = 0;
        while i < len {
            values.push(if i / width == i % width {
                scalar
            } else {
                F::zero()
            });
            i += 1;
        }
        Self::new(width, values)
    }
    /// Validate shape against a trusted width.
    pub fn validate(&self, width: usize) -> Result<(), ShapeError> {
        if width == 0 || self.width != width || width.checked_mul(width) != Some(self.values.len())
        {
            return Err(ShapeError("matrix dimensions"));
        }
        Ok(())
    }
    /// Matrix width.
    pub fn width(&self) -> usize {
        self.width
    }
    /// Row-major coefficients.
    pub fn values(&self) -> &[F] {
        &self.values
    }
    /// Return `Some(s)` if this matrix equals `s * I`, else `None`.
    #[inline]
    pub fn scalar_multiple(&self) -> Option<F> {
        let w = self.width;
        if w == 0 || self.values.len() != w * w {
            return None;
        }
        let s = self.values[0];
        let zero = F::zero();
        for r in 0..w {
            let row = &self.values[r * w..(r + 1) * w];
            for (c, &v) in row.iter().enumerate() {
                if r == c {
                    if v != s {
                        return None;
                    }
                } else if v != zero {
                    return None;
                }
            }
        }
        Some(s)
    }
    /// Add a matrix-vector product to `out` (dimensions must match).
    pub fn add_mul(&self, vector: &[F], out: &mut [F]) {
        assert_eq!(vector.len(), self.width);
        assert_eq!(out.len(), self.width);
        for (row, out) in self.values.chunks_exact(self.width).zip(out) {
            for (&coefficient, &value) in row.iter().zip(vector) {
                *out += coefficient * value;
            }
        }
    }
    // Accumulate one column of a matrix or vector in increasing inner
    // index order. A nonzero initial value composes two such products.
    #[inline]
    fn column(&self, row: usize, right: &[F], stride: usize, col: usize, mut value: F) -> F {
        let mut j = 0;
        while j < self.width {
            value += self.values[row * self.width + j] * right[j * stride + col];
            j += 1;
        }
        value
    }
    /// Evaluate a single column vector with the same order as `add_mul`.
    pub fn mul_vector(&self, vector: &[F]) -> Result<Vec<F>, ShapeError> {
        self.validate(vector.len())?;
        let mut result = Vec::with_capacity(self.width);
        let mut i = 0;
        while i < self.width {
            result.push(self.column(i, vector, 1, 0, F::zero()));
            i += 1;
        }
        Ok(result)
    }
    /// Multiply two matrices, preserving their order.
    pub fn mul(&self, right: &Self) -> Result<Self, ShapeError> {
        self.validate(self.width)?;
        right.validate(self.width)?;
        let k = self.width;
        let mut result = Vec::with_capacity(k * k);
        let mut i = 0;
        while i < k * k {
            result.push(self.column(i / k, &right.values, k, i % k, F::zero()));
            i += 1;
        }
        Self::new(k, result)
    }
}

/// The two matrices selecting the zero and one slices of a variable.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct MatrixPair<F> {
    /// Weight of the zero slice.
    pub zero: Matrix<F>,
    /// Weight of the one slice.
    pub one: Matrix<F>,
}

impl<F: Field> MatrixPair<F> {
    /// Apply the zero selector first and accumulate the one selector.
    pub fn combine(&self, left: &[F], right: &[F]) -> Result<Vec<F>, ShapeError> {
        let width = left.len();
        self.validate(width)?;
        if right.len() != width {
            return Err(ShapeError("matrix pair vector width"));
        }
        let mut out = Vec::with_capacity(width);
        let mut i = 0;
        while i < width {
            let a = self.zero.column(i, left, 1, 0, F::zero());
            out.push(self.one.column(i, right, 1, 0, a));
            i += 1;
        }
        Ok(out)
    }
    /// Validate both matrices against a trusted packing width.
    pub fn validate(&self, width: usize) -> Result<(), ShapeError> {
        self.zero.validate(width)?;
        self.one.validate(width)
    }
}

/// Copy a row of field elements into canonical representatives in wire order.
pub fn canonical_entries<F: Field>(values: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(values.len());
    let mut i = 0;
    while i < values.len() {
        out.push(values[i].canonicalized());
        i += 1;
    }
    out
}

impl<F: Field> Matrix<F> {
    fn has_shape(&self, width: usize, area: usize) -> bool {
        self.width == width && self.values.len() == area
    }

    fn canonical_copy(&self) -> Self {
        Self {
            width: self.width,
            values: canonical_entries(&self.values),
        }
    }
}

impl<F: Field> MatrixPair<F> {
    /// Validate and canonicalize both selectors before hashing an ordered query.
    pub fn canonical_pair(&self, width: usize) -> Option<Self> {
        if width == 0 {
            return None;
        }
        let Some(area) = width.checked_mul(width) else {
            return None;
        };
        if !self.zero.has_shape(width, area) || !self.one.has_shape(width, area) {
            return None;
        }
        Some(Self {
            zero: self.zero.canonical_copy(),
            one: self.one.canonical_copy(),
        })
    }
}

/// Expand an ordered query into one matrix weight per Boolean index.
pub fn matrix_weights<F: Field>(
    width: usize,
    query: &[MatrixPair<F>],
) -> Result<Vec<Matrix<F>>, ShapeError> {
    let mut weights = vec![Matrix::identity(width)?];
    for pair in query {
        pair.validate(width)?;
        let mut next = Vec::with_capacity(weights.len() * 2);
        for weight in &weights {
            next.push(pair.zero.mul(weight)?);
        }
        for weight in &weights {
            next.push(pair.one.mul(weight)?);
        }
        weights = next;
    }
    Ok(weights)
}

/// Evaluate the public scalar-prefix mask without materializing its Boolean
/// table. The first `active_scalars` flattened entries are one, including a
/// possible partial lane vector. Work is O(width² * query.len()).
pub fn evaluate_prefix_indicator<F: Field>(
    width: usize,
    query: &[MatrixPair<F>],
    active_scalars: usize,
) -> Result<Vec<F>, ShapeError> {
    let cells = 1usize
        .checked_shl(u32::try_from(query.len()).map_err(|_| ShapeError("variable count overflow"))?)
        .ok_or(ShapeError("variable count overflow"))?;
    let capacity = cells
        .checked_mul(width)
        .ok_or(ShapeError("mask capacity overflow"))?;
    if width == 0 || active_scalars > capacity {
        return Err(ShapeError("prefix mask length or width"));
    }
    for pair in query {
        pair.validate(width)?;
    }
    let mut all = Vec::with_capacity(query.len() + 1);
    all.push(vec![F::one(); width]);
    for pair in query {
        let mut next = vec![F::zero(); width];
        pair.zero.add_mul(all.last().unwrap(), &mut next);
        pair.one.add_mul(all.last().unwrap(), &mut next);
        all.push(next);
    }
    fn prefix<F: Field>(
        width: usize,
        query: &[MatrixPair<F>],
        all: &[Vec<F>],
        count: usize,
    ) -> Vec<F> {
        let n = query.len();
        if count == 0 {
            return vec![F::zero(); width];
        }
        if count == 1usize << n {
            return all[n].clone();
        }
        let half = 1usize << (n - 1);
        let lower = prefix(
            width,
            &query[..n - 1],
            all,
            if count <= half { count } else { count - half },
        );
        let mut result = vec![F::zero(); width];
        if count <= half {
            query[n - 1].zero.add_mul(&lower, &mut result);
        } else {
            query[n - 1].zero.add_mul(&all[n - 1], &mut result);
            query[n - 1].one.add_mul(&lower, &mut result);
        }
        result
    }
    let full = active_scalars / width;
    let tail = active_scalars % width;
    let mut result = prefix(width, query, &all, full);
    if tail != 0 {
        let mut vector = vec![F::zero(); width];
        vector[..tail].fill(F::one());
        for (bit, pair) in query.iter().enumerate() {
            let mut next = vec![F::zero(); width];
            if (full >> bit) & 1 == 0 {
                pair.zero.add_mul(&vector, &mut next);
            } else {
                pair.one.add_mul(&vector, &mut next);
            }
            vector = next;
        }
        for (out, value) in result.iter_mut().zip(vector) {
            *out += value;
        }
    }
    Ok(result)
}

#[cfg(test)]
#[test]
fn owned_canonicalization_matches_borrowed_across_chunk_boundaries() {
    use crate::Goldilocks as G;
    let p = G::MODULUS_VALUE;
    let raw = [p, p + 1, 0, p - 1, u64::MAX, 1, 17];
    for len in [1, 4095, 4096, 16383, 16384, 16385, 20483] {
        let words = (0..len).map(|i| G::new(raw[i % raw.len()])).collect();
        let mut table = PackedTable::new(0, len, words).unwrap();
        let ptr = table.values().as_ptr();
        let expected = canonical_entries(table.values());
        table.canonicalize_in_place();
        assert_eq!(ptr, table.values().as_ptr());
        assert_eq!(table.values(), expected);
        for (i, word) in table.values().iter().enumerate() {
            assert!(word.is_canonical());
            assert_eq!(word.value(), raw[i % raw.len()] % p);
        }
    }
}

#[cfg(test)]
mod prefix_tests {
    use super::*;
    use crate::BabyBear as F;
    use num_traits::{One, Zero};
    #[test]
    fn public_prefix_matches_materialized_noncommuting_queries() {
        for n in 0..=5 {
            for width in [1, 3, 8] {
                let query: Vec<_> = (0..n)
                    .map(|bit| MatrixPair {
                        zero: Matrix::new(
                            width,
                            (0..width * width)
                                .map(|i| F::new((i * 3 + bit + 1) as u32))
                                .collect(),
                        )
                        .unwrap(),
                        one: Matrix::new(
                            width,
                            (0..width * width)
                                .map(|i| F::new((i * 7 + bit + 4) as u32))
                                .collect(),
                        )
                        .unwrap(),
                    })
                    .collect();
                let capacity = (1 << n) * width;
                for count in 0..=capacity {
                    let table = PackedTable::new(
                        n,
                        width,
                        (0..capacity)
                            .map(|i| if i < count { F::one() } else { F::zero() })
                            .collect(),
                    )
                    .unwrap();
                    assert_eq!(
                        evaluate_prefix_indicator(width, &query, count).unwrap(),
                        table.evaluate(&query).unwrap()
                    );
                }
                assert!(evaluate_prefix_indicator(width, &query, capacity + 1).is_err());
            }
        }
        assert!(evaluate_prefix_indicator::<F>(0, &[], 0).is_err());
        // A virtual 2^40-cell table must not allocate space proportional to it.
        let query: Vec<MatrixPair<F>> = vec![
            MatrixPair {
                zero: Matrix::identity(1).unwrap(),
                one: Matrix::identity(1).unwrap()
            };
            40
        ];
        if usize::BITS > 40 {
            assert_eq!(
                evaluate_prefix_indicator(1, &query, (1usize << 39) + 3).unwrap(),
                vec![F::new((((1u64 << 39) + 3) % 2013265921) as u32)]
            );
        }
    }
}

/// Evaluate a public lane vector repeated at every Boolean cell, without
/// allocating that table. Matrix order is the same as ordinary folding.
pub fn evaluate_constant_lanes<F: Field>(
    width: usize,
    query: &[MatrixPair<F>],
    lanes: &[F],
) -> Result<Vec<F>, ShapeError> {
    if width == 0 || lanes.len() != width {
        return Err(ShapeError("constant lane dimensions"));
    }
    let mut value = lanes.to_vec();
    for pair in query {
        pair.validate(width)?;
        let mut next = vec![F::zero(); width];
        pair.zero.add_mul(&value, &mut next);
        pair.one.add_mul(&value, &mut next);
        value = next;
    }
    Ok(value)
}

/// Canonical query authenticating a scalar-to-lanes broadcast. For a constant
/// source, apply `post_matrix` to the authenticated source vector locally.
#[derive(Clone, Debug)]
pub struct BroadcastQuery<F> {
    /// Query against the original (unbroadcast) table.
    pub query: Vec<MatrixPair<F>>,
    /// A terminal transformation only needed for zero-variable sources.
    pub post_matrix: Option<Matrix<F>>,
}
impl<F: Field> BroadcastQuery<F> {
    /// Convert the authenticated canonical value to the broadcast value.
    pub fn apply(&self, value: &[F], width: usize) -> Result<Vec<F>, ShapeError> {
        if width == 0 || value.len() != width {
            return Err(ShapeError("broadcast value dimensions"));
        }
        match &self.post_matrix {
            Some(matrix) => {
                matrix.validate(width)?;
                let mut result = vec![F::zero(); width];
                matrix.add_mul(value, &mut result);
                Ok(result)
            }
            None => Ok(value.to_vec()),
        }
    }
}

/// Pull back a query on A[k*b+l][r]=a[b][l] to the original canonical table.
/// The log2(k) low Boolean variables select a source lane. Their matrix weights
/// form C; C is multiplied on the RIGHT of the first remaining matrix pair.
pub fn broadcast_query<F: Field>(
    source_variables: usize,
    width: usize,
    query: &[MatrixPair<F>],
) -> Result<BroadcastQuery<F>, ShapeError> {
    if !width.is_power_of_two() {
        return Err(ShapeError("broadcast requires power-of-two width"));
    }
    let low = width.ilog2() as usize;
    if source_variables.checked_add(low) != Some(query.len()) {
        return Err(ShapeError("broadcast query variable count"));
    }
    for pair in query {
        pair.validate(width)?;
    }
    let weights = matrix_weights(width, &query[..low])?;
    let ones = vec![F::one(); width];
    let mut coefficients = vec![
        F::zero();
        width
            .checked_mul(width)
            .ok_or(ShapeError("broadcast matrix overflow"))?
    ];
    for (column, matrix) in weights.iter().enumerate() {
        let mut value = vec![F::zero(); width];
        matrix.add_mul(&ones, &mut value);
        for row in 0..width {
            coefficients[row * width + column] = value[row];
        }
    }
    let matrix = Matrix::new(width, coefficients)?;
    let mut canonical = query[low..].to_vec();
    if let Some(first) = canonical.first_mut() {
        first.zero = first.zero.mul(&matrix)?;
        first.one = first.one.mul(&matrix)?;
        Ok(BroadcastQuery {
            query: canonical,
            post_matrix: None,
        })
    } else {
        Ok(BroadcastQuery {
            query: canonical,
            post_matrix: Some(matrix),
        })
    }
}

#[cfg(test)]
mod broadcast_tests {
    use super::*;
    use crate::{BabyBear, Goldilocks, PrimeField};
    fn check<F: PrimeField + From<usize>>() {
        for n in [0, 1, 3] {
            for width in [1usize, 2, 4, 8] {
                let values: Vec<_> = (0..(1 << n) * width).map(|i| F::from(i + 1)).collect();
                let source = PackedTable::new(n, width, values.clone()).unwrap();
                let broadcast = PackedTable::new(
                    n + width.ilog2() as usize,
                    width,
                    values.iter().flat_map(|&v| vec![v; width]).collect(),
                )
                .unwrap();
                let query: Vec<_> = (0..broadcast.num_vars())
                    .map(|i| MatrixPair {
                        zero: Matrix::new(
                            width,
                            (0..width * width)
                                .map(|j| F::from(i * 17 + j * 3 + 1))
                                .collect(),
                        )
                        .unwrap(),
                        one: Matrix::new(
                            width,
                            (0..width * width)
                                .map(|j| F::from(i * 13 + j * 7 + 23))
                                .collect(),
                        )
                        .unwrap(),
                    })
                    .collect();
                let pulled = broadcast_query(n, width, &query).unwrap();
                assert_eq!(
                    pulled
                        .apply(&source.evaluate(&pulled.query).unwrap(), width)
                        .unwrap(),
                    broadcast.evaluate(&query).unwrap()
                );
                let lanes: Vec<_> = (0..width).map(|i| F::from(i + 3)).collect();
                let constant = PackedTable::new(
                    broadcast.num_vars(),
                    width,
                    (0..1 << broadcast.num_vars())
                        .flat_map(|_| lanes.clone())
                        .collect(),
                )
                .unwrap();
                assert_eq!(
                    evaluate_constant_lanes(width, &query, &lanes).unwrap(),
                    constant.evaluate(&query).unwrap()
                );
                if n > 0 && width > 1 {
                    // Reversing C and the first high matrix is generally wrong.
                    let low = width.ilog2() as usize;
                    let c = broadcast_query(0, width, &query[..low])
                        .unwrap()
                        .post_matrix
                        .unwrap();
                    let mut wrong = query[low..].to_vec();
                    wrong[0].zero = c.mul(&wrong[0].zero).unwrap();
                    wrong[0].one = c.mul(&wrong[0].one).unwrap();
                    assert_ne!(
                        source.evaluate(&wrong).unwrap(),
                        broadcast.evaluate(&query).unwrap()
                    );
                }
            }
        }
    }
    #[test]
    fn broadcast_pullback_matches_noncommuting_tables() {
        check::<BabyBear>();
        check::<Goldilocks>();
    }
    #[test]
    fn broadcast_rejects_invalid_dimensions() {
        assert!(broadcast_query::<BabyBear>(0, 3, &[]).is_err());
        assert!(broadcast_query::<BabyBear>(1, 2, &[]).is_err());
        assert!(evaluate_constant_lanes::<BabyBear>(0, &[], &[]).is_err());
    }
}

#[cfg(test)]
mod constant_fold_tests {
    use super::*;
    use crate::{BabyBear, Goldilocks, PrimeField};
    fn check<F: PrimeField + From<usize>>() {
        for width in [1, 3, 8] {
            let n = 4;
            let lanes: Vec<_> = (0..width).map(|i| F::from(i + 3)).collect();
            let table =
                PackedTable::new(n, width, (0..1 << n).flat_map(|_| lanes.clone()).collect())
                    .unwrap();
            assert_eq!(table.constant_lanes().unwrap(), Some(lanes.as_slice()));
            let query: Vec<_> = (0..n)
                .map(|i| MatrixPair {
                    zero: Matrix::new(
                        width,
                        (0..width * width)
                            .map(|j| F::from(i * 5 + j * 3 + 1))
                            .collect(),
                    )
                    .unwrap(),
                    one: Matrix::new(
                        width,
                        (0..width * width)
                            .map(|j| F::from(i * 11 + j * 7 + 2))
                            .collect(),
                    )
                    .unwrap(),
                })
                .collect();
            let mut expected = vec![F::zero(); width];
            for matrix in matrix_weights(width, &query).unwrap() {
                matrix.add_mul(&lanes, &mut expected);
            }
            assert_eq!(table.evaluate(&query).unwrap(), expected);
            let mut allocating = table.clone();
            let mut owned = table;
            for pair in &query {
                allocating = allocating.fold(pair).unwrap();
                owned.fold_in_place(pair).unwrap();
                assert_eq!(allocating.values(), owned.values());
            }
            assert_eq!(owned.values(), expected.as_slice());
            let changed =
                PackedTable::new(1, width, (0..2 * width).map(|i| F::from(i)).collect()).unwrap();
            assert!(changed.constant_lanes().unwrap().is_none());
        }
    }
    #[test]
    fn constant_folds_match_expanded_ordered_weights() {
        check::<BabyBear>();
        check::<Goldilocks>();
    }
    #[test]
    fn lazy_goldilocks_constant_cells_are_equal_as_field_values() {
        use num_traits::Zero;
        let zero = Goldilocks::zero();
        let lazy = Goldilocks::new(Goldilocks::MODULUS_VALUE);
        let table = PackedTable::new(2, 1, vec![zero, lazy, lazy, zero]).unwrap();
        assert!(table.constant_lanes().unwrap().is_some());
        let pair = MatrixPair {
            zero: Matrix::new(1, vec![Goldilocks::from(7)]).unwrap(),
            one: Matrix::new(1, vec![Goldilocks::from(9)]).unwrap(),
        };
        assert_eq!(table.evaluate(&[pair.clone(), pair]).unwrap(), vec![zero]);
    }

    #[test]
    fn split_tensor_matches_step_by_step_fold() {
        use num_traits::Zero;
        for (n, width) in [(10usize, 4usize), (11, 4), (10, 8)] {
            let total = (1usize << n) * width;
            let active = (total * 3) / 5 + 3;
            let vals: Vec<Goldilocks> = (0..total)
                .map(|i| {
                    if i < active {
                        Goldilocks::new((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(17))
                    } else {
                        Goldilocks::zero()
                    }
                })
                .collect();
            let table = PackedTable::new(n, width, vals).unwrap();
            let query: Vec<_> = (0..n)
                .map(|i| MatrixPair {
                    zero: Matrix::new(
                        width,
                        (0..width * width)
                            .map(|j| Goldilocks::from(i * 13 + j * 5 + 3))
                            .collect(),
                    )
                    .unwrap(),
                    one: Matrix::new(
                        width,
                        (0..width * width)
                            .map(|j| Goldilocks::from(i * 17 + j * 11 + 7))
                            .collect(),
                    )
                    .unwrap(),
                })
                .collect();
            let got = table.evaluate(&query).unwrap();
            let mut folded = table;
            for pair in &query {
                folded.fold_in_place(pair).unwrap();
            }
            assert_eq!(got, folded.values());
        }
    }
}
#[cfg(test)]
mod column_tests {
    use super::*;
    use crate::goldilocks::Goldilocks;

    fn raw(values: &[Goldilocks]) -> Vec<u8> {
        bincode::serde::encode_to_vec(values, bincode::config::standard()).unwrap()
    }

    #[test]
    fn row_products_preserve_word_order() {
        for k in [1, 2, 3, 4, 8, 16, 31] {
            let data = |i: usize| {
                let vals = [0, 1, 2, 9223372036854775821, 18446744069414584321, u64::MAX];
                Goldilocks::new(vals[i % vals.len()])
            };
            let mk =
                |s: usize| Matrix::new(k, (0..k * k).map(|i| data(i * 5 + s)).collect()).unwrap();
            let a = mk(1);
            let b = mk(2);
            let mut original = vec![Goldilocks::new(0); k * k];
            for row in 0..k {
                for j in 0..k {
                    for col in 0..k {
                        original[row * k + col] += a.values[row * k + j] * b.values[j * k + col];
                    }
                }
            }
            assert_eq!(raw(a.mul(&b).unwrap().values()), raw(&original));
            let v = (0..k).map(data).collect::<Vec<_>>();
            let w = (1..=k).map(data).collect::<Vec<_>>();
            let mut expected = vec![Goldilocks::new(0); k];
            a.add_mul(&v, &mut expected);
            assert_eq!(raw(&a.mul_vector(&v).unwrap()), raw(&expected));
            b.add_mul(&w, &mut expected);
            let pair = MatrixPair { zero: a, one: b };
            assert_eq!(raw(&pair.combine(&v, &w).unwrap()), raw(&expected));
            assert!(pair.combine(&v, &w[..k - 1]).is_err());
            let id = Matrix::<Goldilocks>::identity(k).unwrap();
            for i in 0..k * k {
                assert_eq!(id.values[i].value(), u64::from(i / k == i % k));
            }
        }
        assert!(Matrix::<Goldilocks>::identity(0).is_err());
        assert!(Matrix::<Goldilocks>::identity(usize::MAX).is_err());
    }
}
