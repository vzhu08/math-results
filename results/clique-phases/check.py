"""Exact finite checks for the phase theorem. Python 3.7+, standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from math import factorial as fac
from operator import mul


def product(xs):
    return reduce(mul, xs, 1)


def falling(x, k):
    return product(x - j for j in range(k))


def partitions(r, cap):
    if not r:
        yield ()
    for j in range(min(r, cap), 0, -1):
        for rest in partitions(r - j, j):
            yield (j,) + rest


def counts(r, s, w, g):
    """Unnormalized mass by energy, including the zero energy state."""
    out = defaultdict(Q)
    for a in partitions(r, r):
        ways = falling(s, len(a)) // product(fac(d) for d in Counter(a).values())
        out[sum(map(g, a))] += ways * product(map(w, a))
    return out


def draw(r, s):
    """Count ordered iid draws by restricted growth strings, independently."""
    hist = Counter()

    def visit(parts, left, ways, pairs):
        if left == 0:
            hist[pairs] += ways
            return
        for i, n in enumerate(parts):
            visit(parts[:i] + [n + 1] + parts[i+1:], left - 1, ways, pairs + n)
        if len(parts) < s:
            visit(parts + [1], left - 1, ways * (s - len(parts)), pairs)

    visit([], r, 1, 0)
    return hist


def gain(row, p):
    return sum(v * p**m for m, v in row.items() if m) / sum(row.values())


def pairs(j):
    return j * (j - 1) // 2


def ordinary(j):
    return Q(1, fac(j))


def test():
    models = [
        (ordinary, pairs),
        (lambda j: 1, pairs),
        (lambda j: j + 1, lambda j: j - 1),
        (lambda j: Q(falling(12, j), fac(j)), lambda j: (j - 1)**2),
    ]
    checked = slopes = ratios = 0
    for r in range(3, 11):
        for w, g in models:
            last_d = last_values = last_slopes = None
            for s in range(r-1, r*r+2):
                row = counts(r, s, w, g)
                total = sum(row.values())
                if w is ordinary:
                    assert total == Q(s**r, fac(r))
                    if r <= 7 and s <= r+3:
                        assert draw(r, s) == Counter({m: v*fac(r) for m, v in row.items() if v})
                        checked += 1
                d = row[0] / total
                vals = [gain(row, p) for p in (Q(1, 7), Q(1, 2), Q(99, 100))]
                if last_d is not None:
                    assert d > last_d
                    quotient = [v/u for u, v in zip(last_values, vals)]
                    assert quotient[0] > quotient[1] > quotient[2]
                    ratios += 2
                    step = [(v-u)/(d-last_d) for u, v in zip(last_values, vals)]
                    if last_slopes is not None:
                        assert all(a > b for a, b in zip(last_slopes, step))
                        slopes += len(step)
                    last_slopes = step
                last_d, last_values = d, vals
    print("Full histograms:", checked, "ratio comparisons:", ratios, "slope comparisons:", slopes)


if __name__ == "__main__":
    test()
