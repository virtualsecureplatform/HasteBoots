#!/usr/bin/env python3
"""Run matched full NAND bootstrapping proofs, one backend per process."""

from __future__ import annotations

import argparse
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROLES = ("whir", "projected")
COUNTERS = ("layout", "gates", "seed", "threads", "profile_ns", "preprocess_ns",
            "setup_bytes", "evaluate_ns", "prove_ns", "rotation_ns", "ks_ns",
            "encode_ns", "bytes", "peak_kib")
TIMERS = ("decode_ns", "verify_ns", "wire_ns")
COLUMNS = ("order", "backend", *COUNTERS, *TIMERS, "instance", "cache", "verifier_sha256",
           "proof_sha256", "weights_sha256",
           "executable_sha256", "cpus", "checks")


def sha256(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def parse(output: str, args: list[str], threads: int) -> dict[str, str]:
    lines = [line for line in output.splitlines() if line.startswith("PBS ")]
    if len(lines) != 1:
        raise ValueError("expected exactly one completed PBS report")
    fields = dict(value.split("=", 1) for value in lines[0].split()[1:])
    if [fields[k] for k in ("backend", "layout", "gates", "seed")] != args[:4]:
        raise ValueError("reported configuration differs from invocation")
    if fields["checks"] != "passed" or int(fields["threads"]) != threads:
        raise ValueError("verification controls or thread count")
    if fields["cache"] not in ("true", "false"):
        raise ValueError("missing codeword cache flag")
    for key in ("instance", "verifier_sha256", "proof_sha256"):
        if len(bytes.fromhex(fields[key])) != 32:
            raise ValueError(f"missing {key} fingerprint")
    for key in COUNTERS:
        if int(fields[key]) < 0:
            raise ValueError(key)
    if not all(int(fields[k]) for k in ("prove_ns", "bytes", "setup_bytes")):
        raise ValueError("empty proof or timing")
    series = [[int(t) for t in fields[k].split(",")] for k in TIMERS]
    if any(len(ts) != int(args[4]) + 1 for ts in series):
        raise ValueError("missing timing sample")
    if not all(d > 0 and v > 0 and d + v == w for d, v, w in zip(*series)):
        raise ValueError("inconsistent decode and verification timers")
    return fields


def parse_all(output: str, spec: list[str], threads: int, count: int) -> list[dict[str, str]]:
    lines = [line for line in output.splitlines() if line.startswith("PBS ")]
    if len(lines) != count:
        raise ValueError("incomplete proof sequence")
    rows = [parse(line, spec, threads) for line in lines]
    if count > 1:
        previous = 0
        for i, row in enumerate(rows, 1):
            if int(row["proof_index"]) != i or int(row["proofs_per_key"]) != count:
                raise ValueError("wrong proof index or sequence length")
            through = int(row["through_ns"])
            if through - previous < int(row["wire_ns"].split(",")[0]):
                raise ValueError("inconsistent elapsed first pass")
            previous = through
        for key in ("profile_ns", "preprocess_ns", "setup_bytes", "verifier_sha256", "cache"):
            if len({row[key] for row in rows}) != 1:
                raise ValueError(f"{key} changed within one key")
        for key in ("instance", "proof_sha256"):
            if len({row[key] for row in rows}) != count:
                raise ValueError(f"repeated {key} in fresh proof sequence")
    return rows


def run(args: argparse.Namespace) -> None:
    executable = args.binary.resolve(strict=True)
    setup = args.setup.resolve(strict=True)
    if setup.stat().st_size != 67_960_832:
        raise ValueError("incorrect public projection file size")
    metadata = {"weights_sha256": sha256(setup), "executable_sha256": sha256(executable),
                "cpus": args.cpus or "inherited"}
    env = {**os.environ, "RAYON_NUM_THREADS": str(args.threads)}
    command = (["taskset", "-c", args.cpus] if args.cpus else []) + [str(executable)]
    order = 0
    count = args.proofs_per_key
    extra = ("proof_index", "proofs_per_key", "through_ns") if count > 1 else ()
    with args.output.open("x", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=COLUMNS + extra, lineterminator="\n")
        writer.writeheader()
        for i in range(args.pairs):
            # Rotate the layout order and alternate which backend runs first
            # independently within each configuration.
            layouts = args.layouts[::-1] if i % 2 else args.layouts
            for gates in args.gates:
                for layout in layouts:
                    pair = []
                    reverse = (i + layout) % 2
                    for backend in ROLES[::-1] if reverse else ROLES:
                        spec = [backend, str(layout), str(gates), str(args.seed+i), str(args.repeats)]
                        if backend == "projected":
                            spec.append(str(setup))
                        if count > 1:
                            spec.extend(("--proofs-per-key", str(count)))
                        p = subprocess.run(command + spec, env=env, text=True, capture_output=True)
                        if p.returncode:
                            sys.stderr.write(p.stdout + p.stderr)
                            p.check_returncode()
                        rows = parse_all(p.stdout, spec, args.threads, count)
                        for row in rows:
                            order += 1
                            row.update(metadata, order=order)
                            first_ms = int(row["wire_ns"].split(",")[0]) / 1e6
                            print(f"{order:3} {backend:9} v{layout} gates={gates} seed={args.seed+i} "
                                  f"prove={int(row['prove_ns'])/1e9:.3f}s first_wire={first_ms:.2f}ms "
                                  f"bytes={row['bytes']}", file=sys.stderr, flush=True)
                        pair.append(rows)
                    for left, right in zip(*pair):
                        if left["instance"] != right["instance"]:
                            raise ValueError("public keys or ciphertexts differ between paired instances")
                        if left["cache"] != right["cache"]:
                            raise ValueError("lifted row caching differs within a pair")
                        if any(left[k] == right[k] for k in ("verifier_sha256", "proof_sha256")):
                            raise ValueError("the backends produced identical setups or proofs")
                    for rows in pair:
                        writer.writerows(rows)
                    f.flush()
    if metadata["executable_sha256"] != sha256(executable) or metadata["weights_sha256"] != sha256(setup):
        raise ValueError("executable or public setup changed during the run")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("setup", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--proofs-per-key", type=int, default=1,
                   help="verify a sequence of distinct proofs under each prepared key")
    p.add_argument("--pairs", type=int, default=10)
    p.add_argument("--seed", type=int, default=42)
    p.add_argument("--repeats", type=int, default=5)
    p.add_argument("--gates", nargs="+", type=int, default=[2])
    p.add_argument("--layouts", nargs="+", type=int, choices=(16, 17), default=[16, 17])
    p.add_argument("--threads", type=int, default=8)
    p.add_argument("--cpus", help="optional taskset list of physical cores, e.g. 0-7")
    args = p.parse_args()
    if min(args.pairs, args.proofs_per_key, args.repeats, args.threads, *args.gates) < 1:
        p.error("positive sample counts, thread counts, and gate counts required")
    if max(args.gates) > 1024:
        p.error("at most 1024 gates per proof")
    if args.seed < 0 or args.seed + args.pairs > 256:
        p.error("each public fixture seed must fit in a byte")
    if any(len(x) != len(set(x)) for x in (args.layouts, args.gates)):
        p.error("duplicate configuration")
    run(args)


if __name__ == "__main__":
    main()
