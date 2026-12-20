"""Exact finite bridge for the first-crossing classification.

Project led by Juan Soriano. Mathematics and implementation by OpenAI
Codex (GPT-6). The small-start filters follow Jacob Branch's argument.
The medium-range calculation uses convergents of one rational number.
"""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0

from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from math import isqrt, lcm

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assertions.")


def medium():
    """Exclude the window (0.391732,0.391735) for every multiple gq."""
    # A/B = sum_{j=0}^5000 1/j!, without reduction.
    A = B = 1
    for j in range(1, 5001):
        A = A * j + 1
        B *= j
    assert B > 2**50000
    lower = Fraction(A, B)
    upper = Fraction(A + 1, B)
    assert Fraction(391733, 10**6) < (lower - 1 / lower) / 6
    assert (upper - 1 / upper) / 6 < Fraction(391734, 10**6)
    assert Fraction(100, 199999**2) + Fraction(2**40000, B) < Fraction(1, 10**6)
    a, b = A, B
    p0, p = 0, 1
    q0, q = 1, 0
    count = 0
    while b:
        d, r = divmod(a, b)
        p0, p = p, d * p + p0
        q0, q = q, d * q + q0
        if q > 2**20000:
            break
        assert abs(p * q0 - q * p0) == 1
        signed = p * B - q * A
        assert r > 0 and abs(signed) == r
        if signed > 0:
            den = 10**6 * q * signed
            lo = isqrt(391732 * B // den)
            hi = isqrt(391735 * B // den)
            assert lo == hi
            count += 1
        a, b = b, r
    assert q > 2**20000 and count == 2644
    print("PASS  2644 upper convergents through denominator 2^20000")


def check_witnesses():
    for N, seq in enumerate([(1,), (2, 3, 6), (3, 4, 5, 6, 20)], start=1):
        assert tuple(sorted(set(seq))) == seq and seq[0] >= N
        assert sum(Fraction(1, i) for i in seq) == 1
        previous = sum(Fraction(1, i) for i in range(N, N + len(seq) - 1))
        assert previous < 1 <= previous + Fraction(1, N + len(seq) - 1)
    print("PASS  witnesses at N = 1, 2, 3")
    example = (4, 5, 6, 7, 8, 10, 70, 840)
    assert sum(Fraction(1, i) for i in example) == 1
    assert (
        sum(Fraction(1, i) for i in range(4, 10))
        < 1
        <= sum(Fraction(1, i) for i in range(4, 11))
    )
    print("PASS  eight terms at N = 4 without the full prefix")


def candidates(Nmax):
    """Outward rounding, prime support and the weighted omission test."""
    M = 3 * Nmax + 5
    scale = 2**112
    H = list(accumulate((scale // j for j in range(1, M + 1)), initial=0))
    flag = bytearray([1]) * (M + 1)
    flag[0] = flag[1] = 0
    for j in range(2, isqrt(M) + 1):
        if flag[j]:
            flag[j * j :: j] = bytes((M - j * j) // j + 1)
    primes = [j for j, k in enumerate(flag) if k]
    b = 0
    for n in range(4, Nmax + 1):
        while b < n or H[b] - H[n - 1] < scale:
            b += 1
        gap = scale - H[b - 1] + H[n - 1] - (b - n)
        assert gap > 0
        L = scale // gap
        if L < b:
            continue
        loss = H[b] - H[n - 1] + b + 1 - n - scale
        if b >= 16:
            i = bisect_right(primes, b // 2)
            j = bisect_right(primes, b)
            edits = (1 + isqrt(1 + 8 * b * b * loss // scale)) // 2
            # At most one insertion exceeds 3b. Every remaining large
            # prime must divide it. All primes in this band exceed b/2.
            saved = j - i - 2 * edits
            if saved > 0 and (b // 2) ** min(100, saved) > L:
                continue
            if 16 * L < b**4:
                cost = 0
                for p in primes[i:j]:
                    cost += min(
                        (b - p) * scale // (p * b),
                        (2 * p - b) * scale // (2 * p * b),
                        scale // (4 * b),
                    )
                    if cost > loss:
                        break
                if cost > loss:
                    continue
        yield n, b, L


def exact(n, b, L):
    """Exhaust all remaining lists in increasing denominator order."""
    unit = lcm(*range(n, L + 1))
    sums = list(
        accumulate((unit // j if j >= n else 0 for j in range(L + 1)), initial=0)
    )
    visited = 0

    def rec(first, k, target):
        nonlocal visited
        visited += 1
        if target <= 0 or first + k > L + 1:
            return
        if k == 1:
            assert unit % target or not first <= unit // target <= L
            return
        for i in range(max(first, unit // target + 1), L - k + 2):
            if sums[i + k] - sums[i] < target:
                break
            rec(i + 1, k - 1, target - unit // i)

    rec(n, b - n + 1, unit)
    return visited


if __name__ == "__main__":
    check_witnesses()
    cases = list(candidates(100000))
    assert cases == [
        (4, 10, 229),
        (5, 12, 15),
        (6, 15, 31),
        (7, 18, 95),
        (10, 26, 76),
        (11, 29, 556),
        (14, 37, 179),
    ]
    counts = [exact(*case) for case in cases]
    assert counts == [43, 9, 31, 188, 390, 3629, 5509]
    print("PASS  N = 4 through 100000, with 7 residual searches")
    print("      search nodes", *counts)
    medium()
