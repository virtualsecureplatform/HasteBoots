/// SparseMatrix, helper functions
pub mod arithmetic;
/// BrakedownCode, ReedsolomonCode
pub mod code;
/// hash
pub mod hash;
/// Merkle Tree Vector Commitment
pub mod merkle_tree;
/// 8-way AVX-512 multi-buffer SHA-512 (bit-for-bit identical to standard SHA-512)
#[cfg(target_arch = "x86_64")]
pub(crate) mod sha512_avx512;
/// 8-way AVX-512 multi-buffer SHAKE256-512 (bit-for-bit identical to FIPS 202 SHAKE256)
#[cfg(target_arch = "x86_64")]
pub(crate) mod keccak_avx512;
/// 8-way AVX-512 multi-buffer BLAKE3-512 XOF (bit-for-bit identical to `blake3::Hasher::finalize_xof`)
#[cfg(target_arch = "x86_64")]
pub(crate) mod blake3_avx512;
