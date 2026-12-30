#!/usr/bin/env python3
"""Finite-length calculations for the experimental HayateBoots code comparison.

Guruswami and Zheng, Theorem 4.5 and Appendix E.4, revision 1d82ecb.
All cutoff tests are integer inequalities. Each row describes one stage
with fresh uniform field samples, not a compiled or end-to-end security level.
"""

from functools import cache
from math import comb

GOLD = (1 << 64) - (1 << 32) + 1


def least(lo, hi, fits):
    """Smallest feasible integer under a monotone predicate, or None."""
    if not fits(hi):
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        if fits(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


@cache
def upper_log(x):
    """ceil(256 log2 x), including exact powers of two."""
    return (x**256 - 1).bit_length()


def setup_ok(k, n, w, t, bits):
    """Bound probability of a bad projection under independent uniform weights.

    In Theorem 4.5 use binom(n,t) <= 2^n, q >= 2^63 and allocate
    2^-bits equally (rounded down to dyadic) among w terms.
    """
    margin = bits + (w - 1).bit_length()
    if n + t + margin > 63 * (t - k):
        return False
    for r in range(2, w + 1):
        loss = r * (t - k - (w - r))
        # log2 of 2^((w+1)n+1) r^(r(k-r)) (r+1)^n
        cost = 256 * ((w + 1) * n + 1) + upper_log(r) * r * (k - r) + upper_log(r + 1) * n
        if cost + 256 * margin > 256 * 63 * loss:
            return False
    return True


def stage(k, blowup, w, folds, degree, bits):
    """Return t, agreement, spot draws, OOD points for one projected stage."""
    n = k * blowup
    if not (1 < w < k < n and (GOLD - 1) % n == 0 and
            n.bit_count() == k.bit_count() == 1 and 0 < folds and
            degree in (4, 6) and bits > 0):
        raise ValueError("unsupported geometry")
    t = least(k + 1, n - 1, lambda t: setup_ok(k, n, w, t, bits))
    if t is None:
        return None
    # Lemma 4.1 applied to the (w,t)-design in the proof of Thm 4.5.
    agreement = n - w * (n - t) // (w + 1)
    # Lemma E.2 interleaves over Goldilocks. A >= t, so A symbols
    # determine the word on the good setup event.
    size = GOLD * w // (GOLD - n + agreement)
    q = GOLD**degree
    m = k.bit_length() - 1
    limit = n - agreement + 1
    if limit < 2 or (limit + 2) << bits > q:
        return None
    # The Lean proof charges all triples from the child book, including
    # triples with repeated challenges. Their contribution is harmless.
    pairs = comb(size, 2) * sum(q**j for j in range(folds + 1))
    triples = comb(q * size, 3) * sum(q**j for j in range(folds))
    threshold = comb(limit, 2)
    scale = 1 << bits
    samples = least(1, 64, lambda u:
                    scale * (pairs * threshold + triples) * m**u <= threshold * q**u)
    draws = least(1, 1024, lambda d: scale * (agreement - 1)**d <= n**d)
    if samples is None or draws is None:
        return None
    return t, agreement, draws, samples


def search():
    print("degree,k,blowup,folds,width,t,agreement,draws,ood,window_weights")
    for degree, bits in [(4, 131), (6, 268)]:
        for k, folds in [(2**11, 3), (2**18, 3)]:
            for blowup in (2, 4, 8, 16):
                candidates = []
                for w in range(2, 33):
                    result = stage(k, blowup, w, folds, degree, bits)
                    if result:
                        t, a, draws, samples = result
                        # Minimize column queries, then OOD replies, then weight storage.
                        candidates.append((draws, samples, w, t, a))
                if candidates:
                    draws, samples, w, t, a = min(candidates)
                    print(degree, k, blowup, folds, w, t, a, draws, samples,
                          k * blowup * (w - 1), sep=",")


if __name__ == "__main__":
    search()
