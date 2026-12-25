//! Minimal standalone inspector/verifier CLI for HasteBoots Protocol-18/19 self-describing
//! `.hbv18` proof envelopes (strictly `pow_bits == 0`, zero prover or TFHE keygen dependencies).
//!
//! Usage: `v18_verify <proof_envelope.hbv18>`
use snarks::packed_pbs::canonical::classical::inspect_envelope_v18;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 || args[1] == "--help" || args[1] == "-h" {
        eprintln!("Usage: {} <proof_envelope.hbv18>", args[0]);
        std::process::exit(if args.len() == 2 { 0 } else { 2 });
    }
    let path = &args[1];
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error reading {path}: {e}");
            std::process::exit(1);
        }
    };
    let t0 = Instant::now();
    match inspect_envelope_v18(&bytes) {
        Ok(hdr) => {
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            println!(
                "ENVELOPE VALID ({:.1} ms): v{} mode={:?} security={:?} N={} lwe={} gates={} B={} t0={} beep={} zk={} batchfold={} pow_bits={} size={} bytes",
                ms,
                hdr.version,
                hdr.mode,
                hdr.security,
                hdr.n,
                hdr.lwe,
                hdr.num_gates,
                hdr.blowup,
                hdr.queries,
                hdr.beep_samples,
                hdr.zk_mode,
                hdr.batchfold,
                hdr.pow_bits,
                bytes.len(),
            );
        }
        Err(e) => {
            eprintln!("ENVELOPE REJECTED: {e}");
            std::process::exit(1);
        }
    }
}
