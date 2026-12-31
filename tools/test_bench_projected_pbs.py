"""Controls for the paired bootstrapping benchmark driver."""

import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from subprocess import CompletedProcess
from unittest.mock import patch

from bench_projected_pbs import COUNTERS, parse, run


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

    def test_do_not_publish_unmatched_pairs(self):
        with tempfile.TemporaryDirectory() as folder:
            setup = Path(folder) / "public.bin"
            with setup.open("wb") as f:
                f.truncate(67_960_832)
            args = Namespace(binary=Path(__file__), setup=setup, output=Path(folder) / "measure.csv",
                             cpus=None, threads=8, pairs=1, seed=42, layouts=[16], gates=[2], repeats=1)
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
