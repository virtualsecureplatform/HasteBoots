//! Authenticate extension-field MLEs through canonical base-field packed roots.
//! Matrices represent multiplication in the declared polynomial basis. Scalar
//! source lanes are selected before row weights; their map must stay on the
//! RIGHT of the first remaining pair. No source-view commitment is introduced.
use algebra::{
    AbstractExtensionField, Field,
    matrix_weighted::{BroadcastQuery, Matrix, MatrixPair, PackedTable, ShapeError},
};
/// Canonical query plus a local terminal map for zero-variable sources.
pub type Query<F> = BroadcastQuery<F>;
fn dimensions<F: Field, EF: AbstractExtensionField<F>>(width: usize) -> Result<(), ShapeError> {
    if EF::D == 0 || EF::D > width || width.checked_mul(width).is_none() {
        return Err(ShapeError("extension/packing dimension"));
    }
    Ok(())
}
/// Encode a field element as basis coefficients followed by ignored zero lanes.
pub fn vector<F: Field, EF: AbstractExtensionField<F>>(
    width: usize,
    value: EF,
) -> Result<Vec<F>, ShapeError> {
    dimensions::<F, EF>(width)?;
    let mut out = vec![F::zero(); width];
    let c = value.as_base_slice();
    if c.len() > EF::D {
        return Err(ShapeError("extension coefficient count"));
    }
    out[..c.len()].copy_from_slice(c);
    Ok(out)
}
/// Read the meaningful basis coordinates, requiring the projected padding zero.
pub fn element<F: Field, EF: AbstractExtensionField<F>>(
    width: usize,
    value: &[F],
) -> Result<EF, ShapeError> {
    dimensions::<F, EF>(width)?;
    if value.len() != width || value[EF::D..].iter().any(|&v| v != F::zero()) {
        return Err(ShapeError("extension projection/padding"));
    }
    Ok(EF::from_base_slice(&value[..EF::D]))
}
/// Base matrix for multiplication by an extension element; unused lanes vanish.
pub fn multiplication<F: Field, EF: AbstractExtensionField<F>>(
    width: usize,
    value: EF,
) -> Result<Matrix<F>, ShapeError> {
    dimensions::<F, EF>(width)?;
    let mut out = vec![F::zero(); width * width];
    for column in 0..EF::D {
        let product = value * EF::monomial(column);
        for (row, &c) in product.as_base_slice().iter().enumerate() {
            out[row * width + column] = c;
        }
    }
    Matrix::new(width, out)
}
/// Query a helper whose each Boolean cell stores one extension element's
/// coefficients. Unused helper lanes are ignored rather than assumed committed
/// zero. An empty point uses a checked projection after a constant-vector opening.
pub fn coefficients_query<F: Field, EF: AbstractExtensionField<F>>(
    width: usize,
    point: &[EF],
) -> Result<Query<F>, ShapeError> {
    dimensions::<F, EF>(width)?;
    let query = point
        .iter()
        .map(|&x| {
            Ok(MatrixPair {
                zero: multiplication::<F, EF>(width, EF::one() - x)?,
                one: multiplication::<F, EF>(width, x)?,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let post_matrix = if point.is_empty() {
        Some(multiplication::<F, EF>(width, EF::one())?)
    } else {
        None
    };
    Ok(Query { query, post_matrix })
}
/// Query the ordinary extension MLE of a canonical source's flattened scalar
/// entries. Low point bits select lanes; remaining bits select Boolean cells.
pub fn scalar_query<F: Field, EF: AbstractExtensionField<F>>(
    source_vars: usize,
    width: usize,
    point: &[EF],
) -> Result<Query<F>, ShapeError> {
    dimensions::<F, EF>(width)?;
    if !width.is_power_of_two() {
        return Err(ShapeError("scalar source width must be a power of two"));
    }
    let lane_bits = width.ilog2() as usize;
    if source_vars.checked_add(lane_bits) != Some(point.len()) {
        return Err(ShapeError("scalar source point dimension"));
    }
    let mut values = vec![F::zero(); width * width];
    for lane in 0..width {
        let weight = point[..lane_bits]
            .iter()
            .enumerate()
            .fold(EF::one(), |w, (i, &x)| {
                w * if lane >> i & 1 == 1 { x } else { EF::one() - x }
            });
        for (row, &c) in weight.as_base_slice().iter().enumerate() {
            values[row * width + lane] = c;
        }
    }
    let lanes = Matrix::new(width, values)?;
    let mut result = coefficients_query::<F, EF>(width, &point[lane_bits..])?;
    if let Some(first) = result.query.first_mut() {
        first.zero = first.zero.mul(&lanes)?;
        first.one = first.one.mul(&lanes)?;
    } else {
        result.post_matrix = Some(lanes);
    }
    Ok(result)
}

/// Fast direct extension-field MLE evaluation for `scalar_query` across multiple base-field
/// `PackedTable`s sharing the same `point`: replaces `O(width^2)` dense companion-matrix folding
/// with ONE parallel split-`eq` table + lazy 160-bit `EF::dot_base` (plus `half_dup` & active-prefix
/// shortcuts), producing bit-for-bit identical results to `table.evaluate(&scalar_query(...).query)`
/// for all `source_vars >= 1`.
pub fn evaluate_many_scalar_direct<F: algebra::PrimeField, EF: AbstractExtensionField<F>>(
    tables: &[&PackedTable<F>],
    used: &[bool],
    width: usize,
    point: &[EF],
) -> Result<Vec<Vec<F>>, ShapeError> {
    use rayon::prelude::*;
    dimensions::<F, EF>(width)?;
    if !width.is_power_of_two() {
        return Err(ShapeError("scalar source width must be a power of two"));
    }
    let lane_bits = width.ilog2() as usize;
    let total_vars = point.len();
    if total_vars <= lane_bits {
        // `source_vars == 0`: caller uses standard `scalar_query` + `post_matrix`.
        return Err(ShapeError("zero source_vars requires scalar_query"));
    }

    let build_small_eq = |pts: &[EF]| -> Vec<EF> {
        let mut buf = vec![EF::zero(); 1usize << pts.len()];
        buf[0] = EF::one();
        let mut sz = 1usize;
        for &p in pts.iter().rev() {
            let one_m_p = EF::one() - p;
            for i in (0..sz).rev() {
                let v = buf[i];
                buf[2 * i] = v * one_m_p;
                buf[2 * i + 1] = v * p;
            }
            sz *= 2;
        }
        buf
    };

    // Build `eq_half` on `point[..total_vars - 1]` (length `half = 2^{total_vars - 1}`),
    // which handles BOTH `half_dup` tables (top variable cancels: `(1-r)+r = 1`!) and
    // general tables (`(1-r)*dot(eq_half, lo) + r*dot(eq_half, hi)`) with HALF the memory!
    let half_vars = total_vars - 1;
    let eq_half: Vec<EF> = if half_vars < 12 {
        build_small_eq(&point[..half_vars])
    } else {
        let lo_m = half_vars / 2;
        let lo_tbl = build_small_eq(&point[..lo_m]);
        let hi_tbl = build_small_eq(&point[lo_m..half_vars]);
        let lo_len = lo_tbl.len();
        let mut buf = vec![EF::zero(); 1usize << half_vars];
        buf.par_chunks_exact_mut(lo_len)
            .zip(hi_tbl.par_iter())
            .for_each(|(dst, &h)| {
                for (d, &l) in dst.iter_mut().zip(&lo_tbl) {
                    *d = h * l;
                }
            });
        buf
    };
    let top_p = point[total_vars - 1];
    let one_m_top = EF::one() - top_p;
    let half_len = eq_half.len();

    (0..tables.len())
        .into_par_iter()
        .map(|i| {
            if !used[i] {
                return Ok(vec![F::zero(); width]);
            }
            let vals = tables[i].values();
            if vals.len() != 2 * half_len {
                return Err(ShapeError("scalar direct table length mismatch"));
            }
            let lo = &vals[..half_len];
            let hi = &vals[half_len..];
            let ef_val = if lo == hi {
                // `half_dup`: `(1 - top_p) * dot(eq_half, lo) + top_p * dot(eq_half, lo) = dot(eq_half, lo)`!
                let active = lo.iter().rposition(|&v| !v.is_zero()).map_or(0, |p| p + 1);
                if active == 0 {
                    EF::zero()
                } else {
                    EF::dot_base(&eq_half[..active], &lo[..active])
                }
            } else {
                let active_lo = lo.iter().rposition(|&v| !v.is_zero()).map_or(0, |p| p + 1);
                let active_hi = hi.iter().rposition(|&v| !v.is_zero()).map_or(0, |p| p + 1);
                let v_lo = if active_lo == 0 {
                    EF::zero()
                } else {
                    EF::dot_base(&eq_half[..active_lo], &lo[..active_lo])
                };
                let v_hi = if active_hi == 0 {
                    EF::zero()
                } else {
                    EF::dot_base(&eq_half[..active_hi], &hi[..active_hi])
                };
                one_m_top * v_lo + top_p * v_hi
            };
            vector::<F, EF>(width, ef_val)
        })
        .collect()
}

/// Evaluate compact active half-duplicated `u8` witness columns directly at `point` (`total_vars`)
/// without ever materializing full dense `PackedTable<F>` buffers (eliminates `36 GiB` at `K=128`!).
pub fn evaluate_many_scalar_direct_u8_half_dup<
    F: algebra::PrimeField,
    EF: AbstractExtensionField<F>,
>(
    active_u8_cols: &[&[u8]],
    used: &[bool],
    width: usize,
    point: &[EF],
) -> Result<Vec<Vec<F>>, ShapeError> {
    use rayon::prelude::*;
    dimensions::<F, EF>(width)?;
    if !width.is_power_of_two() {
        return Err(ShapeError("scalar source width must be a power of two"));
    }
    let lane_bits = width.ilog2() as usize;
    let total_vars = point.len();
    if total_vars <= lane_bits {
        return Err(ShapeError("zero source_vars requires scalar_query"));
    }
    let build_small_eq = |pts: &[EF]| -> Vec<EF> {
        let mut buf = vec![EF::zero(); 1usize << pts.len()];
        buf[0] = EF::one();
        let mut sz = 1usize;
        for &p in pts.iter().rev() {
            let one_m_p = EF::one() - p;
            for i in (0..sz).rev() {
                let v = buf[i];
                buf[2 * i] = v * one_m_p;
                buf[2 * i + 1] = v * p;
            }
            sz *= 2;
        }
        buf
    };
    let half_vars = total_vars - 1;
    let eq_half: Vec<EF> = if half_vars < 12 {
        build_small_eq(&point[..half_vars])
    } else {
        let lo_m = half_vars / 2;
        let lo_tbl = build_small_eq(&point[..lo_m]);
        let hi_tbl = build_small_eq(&point[lo_m..half_vars]);
        let lo_len = lo_tbl.len();
        let mut buf = vec![EF::zero(); 1usize << half_vars];
        buf.par_chunks_exact_mut(lo_len)
            .zip(hi_tbl.par_iter())
            .for_each(|(dst, &h)| {
                for (d, &l) in dst.iter_mut().zip(&lo_tbl) {
                    *d = h * l;
                }
            });
        buf
    };
    let half_len = eq_half.len();
    let mut u8_lut = [F::zero(); 256];
    let mut cur = F::zero();
    for slot in &mut u8_lut {
        *slot = cur;
        cur += F::one();
    }
    (0..active_u8_cols.len())
        .into_par_iter()
        .map(|i| {
            if !used[i] {
                return Ok(vec![F::zero(); width]);
            }
            let src = active_u8_cols[i];
            if src.len() > half_len {
                return Err(ShapeError("compact u8 half_dup column exceeds half table length"));
            }
            let active = src.iter().rposition(|&b| b != 0).map_or(0, |p| p + 1);
            let mut ef_val = EF::zero();
            if active > 0 {
                const TILE: usize = 4096;
                let mut tmp = [F::zero(); TILE];
                let mut off = 0usize;
                while off < active {
                    let end = (off + TILE).min(active);
                    let len = end - off;
                    for j in 0..len {
                        tmp[j] = u8_lut[src[off + j] as usize];
                    }
                    ef_val += EF::dot_base(&eq_half[off..end], &tmp[..len]);
                    off = end;
                }
            }
            vector::<F, EF>(width, ef_val)
        })
        .collect()
}
/// Build a base-field helper table from extension Boolean values.
pub fn table<F: Field, EF: AbstractExtensionField<F>>(
    num_vars: usize,
    width: usize,
    values: &[EF],
) -> Result<PackedTable<F>, ShapeError> {
    dimensions::<F, EF>(width)?;
    if 1usize.checked_shl(u32::try_from(num_vars).map_err(|_| ShapeError("helper variables"))?)
        != Some(values.len())
    {
        return Err(ShapeError("helper value count"));
    }
    values
        .len()
        .checked_mul(width)
        .ok_or(ShapeError("helper size overflow"))?;
    let mut out = vec![F::zero(); values.len() * width];
    for (out, &value) in out.chunks_exact_mut(width).zip(values) {
        let c = value.as_base_slice();
        out[..c.len()].copy_from_slice(c);
    }
    PackedTable::new(num_vars, width, out)
}
