"""Controls for the paired bootstrapping benchmark driver."""

import csv
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from subprocess import CompletedProcess
from unittest.mock import patch

from bench_projected_pbs import COUNTERS, parse, parse_all, run


def report(args, **changes):
    backend, layout, gates, seed, _ = args[:5]
    salt = "a" if backend == "whir" else "b"
    fields = dict.fromkeys(COUNTERS, "1")
    fields.update(backend=backend, layout=layout, gates=gates, seed=seed, threads="8",
                  instance="c" * 64, proof_sha256=salt * 64, verifier_sha256=salt * 64,
                  checks="passed", cache="false", decode_ns="1,2", verify_ns="2,3", wire_ns="3,5")
    fields.update(changes)
    return "PBS " + " ".join(f"{k}={v}" for k, v in fields.items()) + "\n"


class Benchmark(unittest.TestCase):
    def test_report_requires_checks_and_every_sample(self):
        args = ["projected", "16", "2", "42", "1"]
        line = report(args)
        self.assertEqual(parse("progress\n" + line, args, 8)["wire_ns"], "3,5")
        for bad in ("", line * 2, report(args, seed="9"), report(args, threads="4"),
                    report(args, checks="failed"), report(args, verify_ns="2"),
                    report(args, wire_ns="3,4"), report(args, proof_sha256="ab"),
                    report(args, cache="unknown")):
            with self.assertRaises(ValueError):
                parse(bad, args, 8)

    def test_fresh_sequence(self):
        spec = ["projected", "17", "2", "42", "1", "weights.bin", "--proofs-per-key", "2"]
        a = report(spec, proof_index="1", proofs_per_key="2", through_ns="5")
        b = dict(proof_index="2", proofs_per_key="2", through_ns="10",
                 proof_sha256="d" * 64, instance="e" * 64)
        self.assertEqual(len(parse_all(a + report(spec, **b), spec, 8, 2)), 2)
        for change in (dict(proof_index="1"), dict(proofs_per_key="1"), dict(through_ns="7"),
                       dict(verifier_sha256="f" * 64), dict(instance="c" * 64),
                       dict(proof_sha256="b" * 64), dict(profile_ns="10")):
            with self.assertRaises(ValueError):
                parse_all(a + report(spec, **{**b, **change}), spec, 8, 2)
        with self.assertRaises(ValueError):
            parse_all(a, spec, 8, 2)

    def test_publish_sequences_in_measured_order(self):
        with tempfile.TemporaryDirectory() as folder:
            setup = Path(folder) / "public.bin"
            with setup.open("wb") as f:
                f.truncate(67_960_832)
            args = Namespace(binary=Path(__file__), setup=setup, output=Path(folder) / "measure.csv",
                             cpus=None, threads=8, pairs=2, proofs_per_key=2, seed=42,
                             layouts=[17], gates=[2], repeats=1)

            def fake(cmd, **_):
                self.assertEqual(cmd[-2:], ["--proofs-per-key", "2"])
                digest = "1" if cmd[1] == "whir" else "2"
                a = report(cmd[1:], proof_index="1", proofs_per_key="2", through_ns="5")
                b = report(cmd[1:], proof_index="2", proofs_per_key="2", through_ns="10",
                           proof_sha256=digest * 64, instance="d" * 64)
                return CompletedProcess(cmd, 0, a + b)

            with patch("bench_projected_pbs.sha256", return_value="e" * 64), \
                    patch("bench_projected_pbs.subprocess.run", side_effect=fake), patch("sys.stderr"):
                run(args)
            with args.output.open(newline="") as f:
                records = list(csv.DictReader(f))
            self.assertEqual([int(r["order"]) for r in records], list(range(1, 9)))
            self.assertEqual([int(r["proof_index"]) for r in records], [1, 2] * 4)
            self.assertEqual([r["backend"] for r in records],
                             ["projected"] * 2 + ["whir"] * 4 + ["projected"] * 2)

    def test_do_not_publish_unmatched_pairs(self):
        with tempfile.TemporaryDirectory() as folder:
            setup = Path(folder) / "public.bin"
            with setup.open("wb") as f:
                f.truncate(67_960_832)
            args = Namespace(binary=Path(__file__), setup=setup, output=Path(folder) / "measure.csv",
                             cpus=None, threads=8, pairs=1, proofs_per_key=1, seed=42, layouts=[16], gates=[2], repeats=1)
            for bad in (dict(instance="d" * 64), dict(cache="true"), dict(proof_sha256="a" * 64),
                        dict(verifier_sha256="a" * 64)):
                def fake(cmd, **_):
                    changes = bad if cmd[1] == "projected" else {}
                    return CompletedProcess(cmd, 0, report(cmd[1:], **changes))
                with patch("bench_projected_pbs.sha256", return_value="e" * 64), \
                        patch("bench_projected_pbs.subprocess.run", side_effect=fake), \
                        patch("sys.stderr"), self.assertRaises(ValueError):
                    run(args)
                self.assertEqual(len(args.output.read_text().splitlines()), 1)
                args.output.unlink()


if __name__ == "__main__":
    unittest.main()
