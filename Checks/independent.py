"""Reconstruct the eleventh formal coefficient from Butera–Pernici Table I.

Python 3.9+, standard library. Run with python3 -B independent.py.
The table is a transcription of arXiv:1209.3592v1, pp. 6–7. Each row begins
at q^1 and ends at q^m. Equation (12) enters only in the final comparison.
"""

from collections import Counter
from fractions import Fraction as F
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Run without -O to enable exact checks")

TABLE = """
1
-1 1
1 -2 1
1 2 -3 1
-3 2 4 -4 1
-23 12 -2 7 -5 1
61 -88 33 -8 11 -6 1
813 -652 77 33 -17 16 -7 1
-6145/3 10594/3 -5576/3 782/3 41 -30 22 -8 1
-45837 141125/3 -41404/3 1132/3 595/3 60 -48 29 -9 1
105297 -628610/3 140651 -112408/3 2791 128 94 -72 37 -10 1
3721963 -13319981/3 5431963/3 -788360/3 -4413 7411/3 110/3 148 -103 46 -11 1
-7921783 52372552/3 -13659106 4828108 -2268283/3 90088/3 6760/3 -278/3 228 -142 56 -12 1
-414746143 1643435774/3 -269431329 179124608/3 -14257841/3 -633892/3 80084/3 2163 -282 341 -190 67 -13 1
2545796651/3 -9973026754/5 5176873061/3 -2167816142/3 468273229/3 -78796706/5 347769 23674 6724/3 -1678/3 495 -248 79 -14 1
61362596609 -436050363522/5 727440333881/15 -40303287247/3 1842802906 -1222190629/15 -29340047/5 951902/3 62404/3 7663/3 -2879/3 699 -317 92 -15 1
-124150140027 1518632487582/5 -1406657809016/5 658765700268/5 -103041998423/3 24837980998/5 -1721035544/5 62822606/15 872213/3 53594/3 3198 -1526 963 -398 106 -16 1
-35100413743831/3 791246681603369/45 -160125507535387/15 153498549866917/45 -9120432843283/15 2490068122951/45 -18614162023/15 -6630346477/45 58164043/15 803611/3 14580 12916/3 -6931/3 1298 -492 121 -17 1
23668071765201 -893908363283714/15 870753648372433/15 -441756642770324/15 26108335469563/3 -7738214717002/5 797131628934/5 -119093401726/15 155233339/3 10791224/3 746245/3 31678/3 18163/3 -10124/3 1716 -600 137 -18 1
2798133827599029 -65971006971414364/15 2855597663272273 -9089741189180104/9 1059691462407483/5 -1179114186108353/45 8227897945731/5 -109608216238/9 -18335572678/5 48537033 50129237/15 701276/3 15815/3 8677 -4792 2230 -723 154 -19 1
"""
MAX = 11


def counts(n):
    """Scan pair endpoints. The state lists open chords per crossing component."""
    # The empty state after 2j steps captures the connected completions of size j.
    # Do not let a completed component participate in a longer scan.
    states = Counter({(1,): 1})
    totals = [0]
    for step in range(2, 2 * n + 1):
        next_states = Counter()
        for blocks, ways in states.items():
            active = sum(blocks)
            if active + 1 <= 2 * n - step:
                next_states[blocks + (1,)] += ways
            # Closing a chord joins its component with every later component.
            for index, choices in enumerate(blocks):
                tail = sum(blocks[index:]) - 1
                if tail:
                    next_states[blocks[:index] + (tail,)] += ways * choices
                elif index == 0:
                    next_states[()] += ways
        if step % 2 == 0:
            totals.append(next_states.pop((), 0))
        states = next_states
    return totals


def diagonals(n, a):
    """Order n, from simple cycles and unordered triples of parallel paths."""
    odd_cycle = -2 * a[n - 1]
    theta = F()
    # Choose the positive orientation of the separating axis (factor 1/2).
    # At most one path can have zero transverse axes.
    for i in range((n - 2) // 3 + 1):
        for j in range(max(i, 1), (n - 2 - i) // 2 + 1):
            sizes = (i, j, n - 2 - i - j)
            sym = prod(factorial(r) for r in Counter(sizes).values())
            theta += F(-8 * prod(a[k + 1] for k in sizes), 2 * sym)
    return a[n], odd_cycle, theta


def inverse(values):
    """Reciprocal of a univariate series with constant one."""
    assert values[0] == 1
    answer = [F(1)]
    for m in range(1, len(values)):
        answer.append(-sum(x * y for x, y in zip(values[1:], reversed(answer))))
    return answer


def interpolate(values):
    """Newton interpolation on q = 0, 2, 4, ... in increasing monomial order."""
    row = [F() for _ in values]
    basis = [F(1)]
    for k in range(len(values)):
        for i, b in enumerate(basis):
            row[i] += b * values[0]
        # Multiply binom(q/2, k) by (q-2k)/(2k+2).
        basis = [
            (a - 2 * k * b) / (2 * k + 2) for a, b in zip([F()] + basis, basis + [F()])
        ]
        values = [b - a for a, b in zip(values, values[1:])]
    return row


def table_inverse():
    rows = [list(map(F, line.split())) for line in TABLE.strip().splitlines()]
    assert len(rows) == 20
    assert all(len(p) == m and p[-1] == 1 for m, p in enumerate(rows, 1))
    samples = []
    for q in range(0, 42, 2):
        chi = [F(1)] + [sum(c * q**k for k, c in enumerate(p, 1)) for p in rows]
        assert all(x.denominator == 1 for x in chi)
        if q == 2:
            assert chi == [1] + [2] * 20  # infinite chain
        samples.append(inverse(chi))
    h = [interpolate(list(v)) for v in zip(*samples)]
    assert h[0][0] == 1 and h[1][1] == -1
    for m, p in enumerate(h):
        assert not any(p[max(m // 2, int(m == 1)) + 1 :]), (m, p)
    return h


def times(x, y, limit):
    return [sum(x[i] * y[k - i] for i in range(k + 1)) for k in range(limit + 1)]


def solve(h, n):
    """Solve H(ty, 1/t) = 0 by successive substitution y = 1 + higher terms."""
    y = [F(1)] + [F()] * n
    for r in range(1, n + 1):
        powers = y[: r + 1]
        for m in range(2, 2 * r + 1):
            powers = times(powers, y, r)
            # [t^r] h_m(1/t) t^m y^m
            y[r] += sum(
                b * powers[r - m + k]
                for k, b in enumerate(h[m])
                if b and 0 <= r - m + k <= r
            )
    return y


def coupling(y):
    """atanh(t y)/t as a finite series."""
    n = len(y) - 1
    square = times(y, y, n)
    term = y[:]
    total = term[:]
    for j in range(2, n + 1, 2):
        term = times(term, square, n - j)
        for k, x in enumerate(term):
            total[k + j] += x / (j + 1)
    return total


def main():
    a = counts(MAX)
    print("Connected pairings:", *a[1:])
    h = table_inverse()
    print("m=0..20: integer samples, chain normalization, inverse degree bounds OK")
    assert h[4][2] == a[2]
    print("order  even  odd-cycle  odd-theta  total-odd")
    for n in range(3, MAX + 1):
        even, cycle, theta = diagonals(n, a)
        odd = cycle + theta
        print(n, even, cycle, theta, odd)
        if n < MAX:
            assert (h[2 * n][n], h[2 * n - 1][n - 1]) == (even, odd)
    print("All available top diagonals agree")
    # At order 11 only one coefficient each from m=21 and m=22 survives.
    h.extend([[F()] * (MAX - 1) + [odd], [F()] * MAX + [F(even)]])
    y = solve(h, MAX)
    x = coupling(y)
    r = inverse(x)
    print("q tanh K:", *y)
    print("q K:", *x)
    print("1/(q K):", *r)
    printed = list(
        map(
            F,
            (
                "1 -1 -4/3 -13/3 -979/45 -2009/15 -176749/189 -6648736/945 "
                "-765907148/14175 -5446232381/14175 -829271458256/467775 164976684314/22275"
            ).split(),
        )
    )
    assert r[:MAX] == printed[:MAX]
    shift = r[MAX] - printed[MAX]
    print("Order 11 discrepancy (reconstructed minus printed):", shift)
    print("Missing sum required by (12):", even + odd + shift)
    print("Missing sum from graphs:", even + odd)
    assert shift == F(44136041, 5)
    assert x[MAX] == -8004275


if __name__ == "__main__":
    main()
