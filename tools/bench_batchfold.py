#!/usr/bin/env python3
"""Compare the unmasked ordinary and sparse BatchFold openings in one executable."""
import argparse
import csv
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys

FIELDS = ("preprocess", "prove", "verify", "role0_open", "proof_size", "peak_rss")


def measure(binary, batch, threads):
    command = [str(binary)]
    if batch:
        command.append("--batchfold")
    log = subprocess.check_output(
        command, env={**os.environ, "RAYON_NUM_THREADS": str(threads)}, text=True
    )
    mode = "experimental BatchFold+" if batch else "v13 "
    result = next(line for line in log.splitlines() if line.startswith("[Native WHIR PBS (" + mode))
    breakdown = next(
        line for line in log.splitlines() if line.startswith("[Native WHIR PBS breakdown (" + mode)
    )
    if "SHAKE256-512, B=4, t0=106, pow_bits=18" not in result:
        raise RuntimeError("Unexpected benchmark schedule")
    metrics = dict(re.findall(r"(\w+)=([0-9.]+)", breakdown + " " + result))
    return [metrics[key] for key in FIELDS]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("target/release/examples/native_whir_pbs_benchmark"))
    parser.add_argument("--pairs", type=int, default=6)
    parser.add_argument("--threads", type=int, default=20)
    args = parser.parse_args()
    if min(args.pairs, args.threads) < 1:
        parser.error("pairs and threads must be positive")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("pair", "mode", "preprocess_s", "prove_s", "verify_s", "role0_open_s",
                     "proof_bytes", "peak_rss_mib"))
    samples = {"v13": [], "batchfold": []}
    for i in range(args.pairs):
        for batch in ((False, True) if i % 2 == 0 else (True, False)):
            name = "batchfold" if batch else "v13"
            values = measure(args.binary.resolve(), batch, args.threads)
            samples[name].append(list(map(float, values)))
            writer.writerow([i + 1, name, *values])
            sys.stdout.flush()
    for mode, rows in samples.items():
        medians = [statistics.median(col) for col in zip(*rows)]
        print(mode, dict(zip(FIELDS, medians)), file=sys.stderr)


if __name__ == "__main__":
    main()
