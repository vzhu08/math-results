"""Exact finite examples for the folded wire cost bounds.

Run from the repository root with python -B research/folded_wire/wire_examples.py.
Only finite arithmetic is tested. The limiting assertions use the written proof.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil, factorial


def oscillation(x, support):
    values = [x[i] for i in support]
    return max(values) - min(values)


def transport(x, y, labels, prices, edge_bits):
    """Return the two coarea sums, once directly and once by reordered cuts."""
    assert len(labels) == len(prices)
    assert len(x) == len(y) == len(edge_bits) + 1
    assert all(abs(b - a) <= v - u for a, b, u, v in zip(y, y[1:], x, x[1:]))
    order = sorted(range(len(x)), key=y.__getitem__)
    label_cost = edge_cost = 0
    left = set()
    for i, j in zip(order, order[1:]):
        left.add(i)
        gap = y[j] - y[i]
        label_cost += gap * sum(
            a for e, a in zip(labels, prices) if left.intersection(e) and set(e) - left
        )
        edge_cost += gap * sum(
            w for k, w in enumerate(edge_bits) if (k in left) != (k + 1 in left)
        )
    assert label_cost == sum(oscillation(y, e) * a for e, a in zip(labels, prices))
    assert edge_cost == sum(abs(b - a) * w for a, b, w in zip(y, y[1:], edge_bits))
    return label_cost, edge_cost


def hierarchy(depth):
    """Aligned endpoint pairs at all powers of three, with skipped sites."""
    x = list(range(3**depth + 1))
    spans = [3**k for k in range(depth + 1)]
    labels = [(i, i + t) for t in spans for i in range(0, x[-1], t)]
    table = {}
    for t in spans:
        y = [t - abs(i % (2 * t) - t) for i in x]
        assert all(oscillation(y, e) == min(t, oscillation(x, e)) for e in labels)
        table[t], _ = transport(x, y, labels, [1] * len(labels), list(range(x[-1])))
    lengths = sorted((j - i for i, j in labels), reverse=True)
    for k in range(2 * len(labels) + 3):
        budget = F(k, 2)
        primal = sum(d * (1 - min(1, max(0, budget - j))) for j, d in enumerate(lengths))
        assert primal == max([0] + [f - t * budget for t, f in table.items()])
    return table


def triangular_failure():
    """Three pair equalities form the 2 by 2 matrix product tensor."""
    # A=(a,b;c,d), B=(e,f;g,h), output coefficients by Strassen's rule.
    for ij, jk, ik in product(range(4), repeat=3):
        a, b, c, d = (int(i == ij) for i in range(4))
        e, f, g, h = (int(i == jk) for i in range(4))
        p = (a + d) * (e + h)
        q = (c + d) * e
        r = a * (f - h)
        s = d * (g - e)
        t = (a + b) * h
        u = (c - a) * (e + f)
        v = (b - d) * (g + h)
        value = (p + s - t + v, r + t, q + s, p - q + r + u)[ik]
        assert value == int(ij // 2 == ik // 2 and ij % 2 == jk // 2 and jk % 2 == ik % 2)
    # Every pair at distance one in a unit interval must use both extremes.
    pairs = [(0, 1), (0, 2), (1, 2)]
    assert not any(all(oscillation(y, e) == 1 for e in pairs) for y in product([0, 1], repeat=3))


def rounding():
    """A partial split at a factor z in [1,D] with arbitrary integer D."""
    cases = 0
    for d in range(1, 65):
        for numerator in range(7, 7 * d + 1):
            z = F(numerator, 7)
            q = d // z
            groups = [min(q, d - i) for i in range(0, d, q)]
            assert sum(groups) == d and max(groups) <= d / z
            assert len(groups) == ceil(F(d, q)) <= 2 * z
            for k in (1, len(groups) // 2, len(groups), len(groups) + 1):
                assert F(sum(groups[:k]), d) >= min(1, k / (2 * z))
            cases += 1
    return cases


def covariance():
    """Uniform three-branch example at c=1/3. Constants cancel in covariance."""
    a, b = (0, 1, 1), (0, F(1, 3), 1)
    def mean(x):
        return F(sum(x), 3)

    assert mean(a) - F(1, 3) == mean(b) - F(1, 9) == F(1, 3)

    def cov(x, y):
        return mean([u * v for u, v in zip(x, y)]) - mean(x) * mean(y)

    va, ab, vb = cov(a, a), cov(a, b), cov(b, b)
    assert (va, ab, vb) == (F(2, 9), F(4, 27), F(14, 81))
    assert va * vb - ab * ab == F(4, 243)
    return va, ab, vb


def exact_blocks(n, k):
    """Three equal-mass branches at zero cost, h=1. One run fixes a word
    and all non-singleton values. Compute the exact best such packing.
    """
    sizes = []
    for a in range(n + 1):
        for b in range(n - a + 1):
            m = factorial(n) // (factorial(a) * factorial(b) * factorial(n - a - b))
            # a copies of the singleton branch, b adjacent, n-a-b long.
            sizes.append((2**a, m * 2 ** (n - a)))
    total = sum(area * count for area, count in sizes)
    assert total == 6**n
    packed = 0
    remaining = k
    for area, count in sorted(sizes, reverse=True):
        kept = min(remaining, count)
        packed += area * kept
        remaining -= kept
    lower = max(area * min(k, count) for area, count in sizes)
    upper = sum(area * min(k, count) for area, count in sizes)
    assert lower <= packed <= upper <= total
    return F(lower, total), F(packed, total), F(upper, total)


if __name__ == "__main__":
    for depth in range(5):
        table = hierarchy(depth)
        if depth == 2:
            costs = [f - 2 * t for t, f in table.items()]
            assert costs == [11, 15, 9]
            print("Nine gaps at rate two", costs)
    x, y = [0, 1, 3, 4], [0, 1, 0, 1]
    assert transport(x, y, [(0, 3), (1, 2)], [3, 5], [2, 7, 1]) == (8, 10)
    triangular_failure()
    print("Arbitrary alphabet rounding cases", rounding())
    print("Tied covariance", *covariance())
    print("Type bounds and achieved box mass at n=6, K=1000", *exact_blocks(6, 1000))
