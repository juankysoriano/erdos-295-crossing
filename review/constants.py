"""Arithmetic checks of the Yuan–Gao transfer for Erdős 295.

Python 3 standard library. The asymptotic statements use the prime number
theorem and the estimates in the 19 December 2026 manuscript, not a finite
search. No code from the cited research repositories is executed.
"""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from fractions import Fraction as R
from math import comb, lcm

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assertions.")


def primes(B):
    flags = bytearray([1]) * (B + 1)
    for i in range(2, B + 1):
        if flags[i]:
            yield i
            flags[2 * i :: i] = bytes(max(0, (B - i) // i))


rows = [
    (R(1, 5), R(2, 7)),
    (R(2, 5), R(3, 7)),
    (R(4, 7), R(2, 3)),
    (R(3, 5), R(2, 3)),
    (R(4, 5), R(1)),
    (R(2, 7), R(1, 3)),
]
eps = R(1, 10**7)


def check_constants():
    scale = 10**14
    # Each difference of floors has absolute error below one unit.
    widths = [
        scale // (j + lo + eps) - scale // (j + hi - eps)
        for i, (lo, hi) in enumerate(rows)
        for j in range(int(i == 5), 4096)
    ]
    n = len(widths)
    assert n == 24575
    gain = R(sum(widths) - n, scale)
    assert R("2.7931507") < gain
    assert R(sum(widths) + n, scale) < R("2.7931508")
    print("PASS  interval sum in (2.7931507, 2.7931508)")

    def f(x):
        x = R(x)
        y = (x - 1) / (x + 1)
        n = 160
        a = 2 * x * sum(y ** (2 * i + 1) / (2 * i + 1) for i in range(n))
        err = 2 * x * abs(y) ** (2 * n + 1) / ((2 * n + 1) * (1 - y * y))
        assert err < R(1, 10**18)
        return a

    t = R("1.225940")
    peak = f(7) + 2 * f(t) - f(t - 1) - f(t + 3) + f(t + 4) - f(t + 7)
    contour = f(7) + f(R(9, 2)) + 2 * f(R(1, 2)) - 3 * f(R(7, 2))
    print("PASS  rational enclosures for the series and contour estimates")
    assert R("-.32635") + R("1e-15") < peak < R("-.32634") - R("1e-15")
    assert R("6.542501") + R("1e-15") < contour < R("6.542599") - R("1e-15")
    assert (10 * t + 11) ** 2 < 541 < (10 * R("1.225941") + 11) ** 2
    assert peak + R("0.000001") * 24 < R("-.32631")
    assert R("-.32631") + R(".0001") < R("-.326")
    assert R("-.32635") - R(".0001") > R("-.327")
    assert contour + R(".0001") < R("6.543")
    assert gain - n * 10 * R("1e-12") > R("2.79315")
    assert R("3.00001") - R("2.79315") - R(".326") < R("-.1191")
    assert R("6.543") + R(".327") == R("6.87")
    assert 1 - R("1e-12") - R(".001") * (1 + R("1e-12")) > R(".9989")
    assert R(".9989") - R(".017") == R(".9819")
    assert R("6.87") - 7 * R(".9819") == R("-.0033")
    assert R(".017") * 7 - R(".1191") == R("-.0001")
    assert R(".017") > R(1, 60)
    print("PASS  exponent comparisons in the signed transfer")


def check_rows():
    for i, (lo, hi) in enumerate(rows):
        for t in (lo + eps, hi - eps):
            for r in range(7):
                for w0 in (0, R(1, 10**10)):
                    # u/p=t and 1/p=w0. Test the entire affine box by corners.
                    e = t + (r - 1) * w0
                    assert 0 < e < 1
                    if i <= 1:
                        v = 7 * t + r * w0 - (i + 1)
                        w = 3 * t - i
                        assert 0 < w < 1 and t + e < v < 1 and w + e + t >= 1 - w0
                    elif i <= 3:
                        v = 7 * t + r * w0 - 4
                        w = 3 * t - 1
                        z = 4 * t + (r - 1) * w0 - 2
                        assert 0 < v < z < e and v < w < 1
                        if i == 3:
                            ell = z - v
                            assert (
                                z >= 1 - w0 - t
                                and ell == e - w0 - z
                                and ell >= 0
                                and 2 * ell < 1 - w0 - t
                            )
                    elif i == 5:
                        v = 7 * t + r * w0 - 2
                        w = 3 * t
                        z = 4 * t + (r - 1) * w0 - 1
                        assert 0 < v < z < e and v < w < 1
                    else:
                        z = 4 * t + (r - 1) * w0 - 3
                        assert 0 < 1 - w0 - t <= z < e
    print("PASS  affine residue conditions for the six rows")


def binom(n, k):
    return comb(n, k) if n >= 0 else (-1) ** k * comb(k - n - 1, k)


def check_finite():
    ns = ns2 = large = 0
    count = [0] * 6
    for a in range(71, 171, 2):
        for r in range(7):
            b = 7 * a + r
            g = a + r - 1
            D = lcm(*range(1, 3 * a + 1))
            C = [
                (-1) ** (i + a)
                * comb(b, i)
                * comb(i + a, a)
                * binom(b - 3 * a - 1 - i, g)
                for i in range(b + 1)
            ]
            assert sum(C) == 0
            Q = sum(C[: 3 * a + 1])
            H = [R(0)]
            for j in range(1, b + 1):
                H.append(H[-1] + R(1, j))
            DP = D * sum(
                v * (H[i] - (H[b] if i >= b - 3 * a else 0))
                for i, v in enumerate(C)
                if v
            )
            assert DP.denominator == 1
            DP = DP.numerator
            for p in primes(b):
                if p * p <= b + a or p <= 70:
                    continue
                t = R(a % p, p)
                match = [
                    i for i, (lo, hi) in enumerate(rows) if lo + eps < t < hi - eps
                ]
                if not match or (5 in match and p > a):
                    continue
                # Allow small-p scaling when the exact shifted residue
                # hypotheses of the asymptotic interval table hold.
                u = a % p
                e = u + r - 1
                w = 3 * a % p
                v = b % p
                z = (b - 3 * a - 1) % p
                if not 0 <= e < p:
                    continue
                if match[0] in (0, 1) and not (v > u + e and w + e + u >= p - 1):
                    continue
                if match[0] in (2, 5) and not (v < z < e and v < w):
                    continue
                if 3 in match and not (
                    z >= p - 1 - u
                    and z - v == e - 1 - z
                    and 0 <= 2 * (z - v) < p - 1 - u
                ):
                    continue
                if 4 in match and not p - 1 - u <= z < e:
                    continue
                if p > 3 * a and not b < 2 * p < 10 * a:
                    continue
                mod = p ** len(match)
                for i in match:
                    count[i] += 1
                ns += 1
                ns2 += len(match) > 1
                large += p > 3 * a
                assert Q % mod == DP % mod == 0, (a, r, p, match)
                for start in range(0, b + 1, p):
                    assert sum(C[start : min(3 * a + 1, start + p)]) % mod == 0
                    assert sum(C[max(start, b - 3 * a) : start + p]) % mod == 0
    assert (ns, ns2, large) == (15627, 1323, 9736)
    assert count == [10175, 1192, 2044, 1323, 2034, 182]
    print(
        "PASS  finite divisibility checks, double, large, by row", ns, ns2, large, count
    )


if __name__ == "__main__":
    check_constants()
    check_rows()
    check_finite()
