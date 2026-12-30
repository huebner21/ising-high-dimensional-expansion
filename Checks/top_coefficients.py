"""Two leading inverse-susceptibility diagonals. Run with Python 3.10+ and assertions."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod

assert __debug__
LIMIT = 12


def multiply(x, y):
    return [sum(x[k] * y[n - k] for k in range(n + 1)) for n in range(LIMIT + 1)]


def pairings():
    total = [prod(range(1, 2 * n, 2)) for n in range(LIMIT + 1)]
    powers = [[1] + [0] * LIMIT]
    square = multiply(total, total)
    connected = [0]
    for n in range(1, LIMIT + 1):
        powers.append(multiply(powers[-1], square))
        connected.append(total[n] - sum(connected[j] * powers[j][n - j] for j in range(1, n)))
    return connected


def diagonals(n, a):
    ordered = sum(
        a[i + 1] * a[j + 1] * a[k + 1]
        for i in range(n - 1)
        for j in range(n - 1 - i)
        for k in [n - 2 - i - j]
        if (i, j, k).count(0) <= 1
    )
    return a[n], -2 * a[n - 1] - Fraction(2 * ordered, 3)


def theta_weight(lengths):
    # Independent parity-poset check. Endpoints are vertices 0 and 1.
    edges = []
    vertex = 2
    for length in lengths:
        path = [0, *range(vertex, vertex + length - 1), 1]
        vertex += length - 1
        edges.extend((1 << u) ^ (1 << v) for u, v in zip(path, path[1:]))
    full = (1 << len(edges)) - 1
    boundary = [0]
    for edge in edges:
        boundary += [old ^ edge for old in boundary]
    mu = {0: 1}
    for subset in range(1, full + 1):
        if (boundary[subset] ^ 1).bit_count() == 1:
            mu[subset] = -sum(value for old, value in mu.items() if old & subset == old)
    return 2 * sum(value for subset, value in mu.items() if boundary[full ^ subset] == 0)


if __name__ == "__main__":
    for lengths in combinations_with_replacement(range(1, 6), 3):
        if lengths[1] > 1:
            assert theta_weight(lengths) == -8
    print("Theta weights for all simple theta graphs with paths of length 1 through 5 agree.")
    a = pairings()
    print("n, even, odd")
    for n in range(3, LIMIT + 1):
        print(n, *diagonals(n, a))
    correction = sum(diagonals(11, a))
    assert correction == 3876575300
    # Residual from Table I with the reciprocal series as printed, independently
    # computed in table_cross.py. Numbers here are inputs, not table extraction.
    required = Fraction(19427012541, 5)
    shift = required - correction
    reciprocal = Fraction(164976684314, 22275) + shift
    direct = Fraction(4114666, 5) - shift
    print("Required minus actual order-11 contribution", shift)
    print("Conditional order-11 reciprocal and direct coefficients", reciprocal, direct)
    assert reciprocal == Fraction(361602746969, 22275) and direct == -8004275
