"""Exact cross-check of the required parts of Table I via Tables IV-X.

Run python3 -B higher.py. Requires Python 3.10+ and the two adjacent files
independent.py and higher.dat. Columns of higher.dat are susceptibility index,
power of v, then powers of q from 1 to m (a single constant when m=0).
See Independent.md for the two uniqueness arguments.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from pathlib import Path

from independent import TABLE, interpolate

if not __debug__:
    raise RuntimeError("Run without -O to enable exact checks")

N = 20
R = 7
S = factorial(15)
rows = {(2, 0): [F(1)]}
for m, p in enumerate(TABLE.strip().splitlines(), 1):
    rows[2, m] = list(map(F, p.split()))
for line in Path(__file__).with_name("higher.dat").read_text().splitlines():
    r, m, *p = line.split()
    rows[int(r), int(m)] = list(map(F, p))

assert len(rows) == 8 * (N + 1)
assert all(len(p) == max(1, m) for (_, m), p in rows.items())


def power(a, alpha):
    # For c=a**alpha solve a*Euler(c) = alpha*c*Euler(a).
    c = [[0] * (R + 1) for _ in range(N + 1)]
    c[0][0] = 1
    for m in range(N + 1):
        for r in range(R + 1):
            if m + r == 0:
                continue
            t = sum(
                ((alpha + 1) * (i + j) - m - r) * a[i][j] * c[m - i][r - j]
                for i in range(m + 1)
                for j in range(r + 1)
            )
            assert t % (m + r) == 0
            c[m][r] = t // (m + r)
    return c


# Scale z by S so the series arithmetic uses integers.
samples = []
for d in range(21):
    a = [
        [
            sum(
                x * (2 * d) ** (k + int(m > 0))
                for k, x in enumerate(rows[2 * j + 2, m])
            )
            * (S**j // factorial(2 * j + 1))
            for j in range(R + 1)
        ]
        for m in range(N + 1)
    ]
    assert all(x.denominator == 1 for row in a for x in row)
    a = [[int(x) for x in row] for row in a]
    samples.append([power(a, -2 * i - 1) for i in range(R + 1)])
g = [[[F() for k in range(N + 1)] for m in range(N + 1)] for i in range(R + 1)]
for i in range(R + 1):
    for m in range(21):
        g[i][m] = interpolate([F(s[i][m][i], (2 * i + 1) * S**i) for s in samples])
        if m == 0:
            assert g[i][m][0] == F(1, 2 * i + 1)
        assert not any(g[i][m][max(int(m == 1), m // 2) + 1 :]), (m, i)
for m in range(2, 21):
    for k in range(2, m // 2 + 1):
        for r in range(m - 2 * k + 1, R + 1):
            discrepancy = sum(
                comb(2 * k - 2 + r - i, r - i) * g[i][m][k] for i in range(r + 1)
            )
            assert discrepancy == 0, (m, k, r, discrepancy)
print("Tables I and IV-X satisfy the inverse field degree and saturation identities.")


def animals(d):
    # integer encoding of points in [-7,7]^d, normalized by least site
    steps = {s * 32**j for j in range(d) for s in (-1, 1)}
    layer = {(0,)}
    for n in range(1, 8):
        if n > 1:
            layer = {
                tuple(sorted((*a, b)))
                for a in layer
                for x in a
                for u in steps
                if (b := x + u) > 0 and b not in a
            }
        yield (
            n,
            Counter(
                tuple(
                    (1 << i) + (1 << j)
                    for i, j in combinations(range(n), 2)
                    if sites[j] - sites[i] in steps
                )
                for sites in layer
            ),
        )


def gas(d):
    # Collect Z_T(x,w) by inclusion-exclusion on connected supports.
    polys = Counter()
    for n, masks in animals(d):
        for edges, mult in masks.items():
            sizes = [
                (i.bit_count(), sum((i & e) == e for e in edges)) for i in range(1 << n)
            ]
            for t in range(1, 1 << n):
                u = t
                key = []
                while u:
                    key.append(sizes[u])
                    u = (u - 1) & t
                polys[tuple(sorted(key))] += mult * (-1) ** (n - t.bit_count())
    ans = [Counter() for _ in range(8)]
    for key, mult in polys.items():
        b = [Counter() for _ in range(8)]
        for r in range(1, 8):
            for (s, k), a in Counter(key).items():
                if s == r:
                    b[r][k] += r * a
                if s < r:
                    for j, v in b[r - s].items():
                        b[r][j + k] -= a * v
            for k, v in b[r].items():
                ans[r][k] += mult * v
    return ans


@lru_cache(None)
def binomial(a, m):
    # [v^m] ((1+v)/(1-v))^a
    if m < 0:
        return 0
    if m == 0:
        return 1
    num = 2 * a * binomial(a, m - 1) + (m - 2) * binomial(a, m - 2)
    assert num % m == 0
    return num // m


def pressure(d):
    b = gas(d)
    for m in range(1, 16):
        # Gas activities x = exp(-2h-4dK) and w = exp(4K)
        amplitudes = [F()] + [
            F(sum(c * binomial(2 * (k - d * ell), m) for k, c in b[ell].items()), ell)
            for ell in range(1, 8)
        ]
        # u = exp(-2h), 1-z=4u/(1+u)^2
        high = [F(d, m) if m % 2 else F()] + [
            sum(amplitudes[ell] * ell * comb(2 * r, r - ell) for ell in range(1, r + 1))
            / (r * 4**r)
            for r in range(1, 8)
        ]
        yield (
            m,
            [
                (-1) ** i * sum(high[r] * comb(r, i) for r in range(i, 8))
                for i in range(8)
            ],
        )


def times(a, b):
    return [sum(a[i] * b[r - i] for i in range(r + 1)) for r in range(9)]


# Field powers (atanh sqrt(z))^(2j)/(2j)! through degree 8.
square = [F()] + [
    sum(F(1, (2 * k + 1) * (2 * i - 2 * k - 1)) for k in range(i)) for i in range(1, 9)
]
field = [[F(1)] + [F()] * 8]
for j in range(1, 9):
    field.append([x / (2 * j * (2 * j - 1)) for x in times(field[-1], square)])


# Two ambiguous minus signs in the extracted chi_4 row at m=18.
# Check that even varying chi_2 simultaneously leaves no freedom.
for k in (7, 12):
    r = max(0, 19 - 2 * k)
    alpha = [
        sum(F(comb(2 * k - 3 + j - i, j - i), 2 * i + 1) for i in range(j + 1))
        for j in range(9)
    ]
    beta = times(alpha, square)
    assert r + 1 <= R
    assert alpha[r] * beta[r + 1] != alpha[r + 1] * beta[r]


def coeff(a, r):
    # [z^r] of a(z)/(1-z)^8
    return sum(a[i] * comb(r - i + 7, 7) for i in range(r + 1))


def check(d):
    values = []
    for m, p in pressure(d):
        chi = [F()] + [
            sum(x * (2 * d) ** k for k, x in enumerate(rows[2 * j, m], 1))
            for j in range(1, 9)
        ]
        p.append(F())
        # After subtracting the low-density Taylor jet, the numerator
        # vanishes to order 8 at z=1. Unknowns are the constant (m even)
        # and chi_2. The quotient has degree at most m-8.
        residual = [
            sum(chi[j] * field[j][i] for j in range(2, 9)) - p[i] for i in range(9)
        ]
        r = max(0, m - 7)
        if m % 2:
            r = max(r, 1)
            c = -coeff(residual, r) / coeff(field[1], r)
            constant = F()
        else:

            def eliminate(a):
                return coeff(a, r + 1) * comb(r + 7, 7) - coeff(a, r) * comb(r + 8, 7)

            c = -eliminate(residual) / eliminate(field[1])
            constant = -(coeff(residual, r) + c * coeff(field[1], r)) / comb(r + 7, 7)
        assert c == chi[1] and c.denominator == 1, (d, m, c, chi[1])
        values.append(int(c))
        residual = [
            u + c * v + constant * w for u, v, w in zip(residual, field[1], field[0])
        ]
        assert all(coeff(residual, r) == 0 for r in range(max(0, m - 7), 9))
    print("d =", d, "  independently inferred v^1 through v^15:", *values, flush=True)


for d in range(1, 5):
    check(d)

# For m<=15 the four samples determine the remaining q^1..q^4.
# For m>=16 only the indicated upper powers matter.
count = 0
for m in range(1, 21):
    for k in range(1 if m <= 15 else m - 11, m + 1):
        if m <= 15 and k <= 4:
            continue
        r = max(0, m - 2 * k + 1)
        assert r <= R and k >= 2
        # Coefficient sensitivity to an error in the candidate chi_2 entry
        sensitivity = sum(
            F(comb(2 * k - 3 + r - i, r - i), 2 * i + 1) for i in range(r + 1)
        )
        assert sensitivity > 0
        count += 1
print(count, "individual coefficients determined by inverse field identities.")
print("All Table I entries needed through order 11 are uniquely consistent.")
