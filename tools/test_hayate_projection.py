"""Regression tests for the two HayateProjectionProfile geometries."""

import re
import unittest
from pathlib import Path
from math import comb

from hayate_projection import GOLD, setup_ok, stage, upper_log


class Projection(unittest.TestCase):
    def test_log_rounding(self):
        for x in range(2, 34):
            self.assertLess(1 << (upper_log(x) - 1), x**256)
            self.assertLessEqual(x**256, 1 << upper_log(x))

    def test_kernel_checked_profiles(self):
        for k, t, agreement in [(2048, 2777, 3379), (262144, 354410, 431540)]:
            n = 4 * k
            self.assertEqual(stage(k, 4, 8, 3, 6, 268), (t, agreement, 210, 6))
            self.assertFalse(setup_ok(k, n, 8, t - 1, 268))
            self.assertEqual(agreement, t + (n - t + 8) // 9)
            self.assertLess(n**209, (agreement - 1)**209 << 268)
            self.assertGreaterEqual(n**210, (agreement - 1)**210 << 268)

    def test_setup_against_unrounded_theorem(self):
        # Check the eight summands of Theorem 4.5 directly on the short row.
        k, n, w, t = 2048, 8192, 8, 2777
        self.assertLessEqual(comb(n, t) << (t + 271), GOLD**(t - k))
        for r in range(2, w + 1):
            left = r**(r * (k - r)) * (r + 1)**n
            self.assertLessEqual(left << ((w + 1) * n + 1 + 271),
                                 GOLD**(r * (t - k - w + r)))

    def test_recursive_stages(self):
        rust = Path(__file__).resolve().parents[1] / "pcs/examples/hayate_codes/reduction.rs"
        geometry = rust.read_text().split("let geometry:", 1)[1].split("let mut rng", 1)[0]
        stages = [tuple(map(int, values)) for values in re.findall(
            r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", geometry)]
        self.assertEqual(len(stages), 6)
        self.assertEqual([stages[i][:2] for i in (0, 4)], [(262144, 8), (2048, 1)])
        for k, rows, rate, width, samples, draws in stages:
            with self.subTest(k=k):
                folds = max(1, rows.bit_length() - 1)
                self.assertEqual(stage(k, rate, width, folds, 6, 268)[2:], (draws, samples))

    def test_invalid_and_unattainable(self):
        for k, b, w in [(7, 4, 2), (64, 3, 2), (64, 4, 64)]:
            with self.assertRaises(ValueError):
                stage(k, b, w, 3, 6, 268)
        self.assertIsNone(stage(2048, 4, 8, 3, 4, 268))


if __name__ == "__main__":
    unittest.main()
