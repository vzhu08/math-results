"""Exact finite tests for the dyadic sum. Run with Python 3 without -O."""

from collections import Counter
from fractions import Fraction as Q


def cutoff(base, target):
    """First r with base^(2^r) >= target, on base > 1."""
    assert base > 1
    r = 0
    while base < target:
        base *= base
        r += 1
    return r


def check(a, b, delta):
    assert a > 1 and b > 1 and 0 < delta <= 1
    d = 1 + delta
    r = 1 + 1 / delta
    h = max(d, a / r)
    k = cutoff(b, a * r)
    m = cutoff(h, a * r)
    limit = cutoff(d, d * r**2)
    j = max(0, k - m)
    assert 1 <= m <= limit and k - j + 1 <= limit + 1
    if a >= r**2:
        assert m <= 2

    def term(i):
        return a**i / b**(2**i)

    window = sum(term(i) for i in range(j, k + 1))
    if j == 0:
        prefix, branch = Q(0), "empty"
    elif a <= d * r:
        prefix, branch = (a**j - 1) / (a - 1), "geometric"
    else:
        prefix, branch = delta * term(j), "reversed"
    bound = prefix + window + delta * term(k)

    # Independent full prefix by ratios. Majorize from k+1 using its
    # own ratio to k+2, which bounds every subsequent ratio.
    power = b
    u = 1 / power
    partial = Q(0)
    for _ in range(k + 1):
        partial += u
        u *= a / power
        power *= power
    assert power > a
    assert partial + u / (1 - a / power) <= bound <= d * partial
    return branch, k, m, limit


def cases():
    for power in range(7):
        delta = Q(1, 2**power)
        r = 1 + 1 / delta
        split = (1 + delta) * r
        for a in sorted({Q(65, 64), Q(3, 2), Q(2), Q(7), Q(31),
                         split - Q(1, 64), split, split + Q(1, 64),
                         r**2, r**4}):
            for b in sorted({Q(129, 128), Q(17, 16), Q(5, 4), Q(3, 2),
                             Q(2), Q(5), Q(64), a, a * r,
                             a * r - Q(1, 64), a * r + Q(1, 64)}):
                yield a, b, delta


if __name__ == "__main__":
    counts = Counter()
    max_k = max_m = initial = threshold = 0
    for a, b, delta in cases():
        branch, k, m, limit = check(a, b, delta)
        counts[branch] += 1
        max_k, max_m = max(max_k, k), max(max_m, m)
        initial += (k == 0)
        threshold += (a == (1 + delta) * (1 + 1 / delta))
    assert len(counts) == 3 and initial and threshold
    print("Cases", sum(counts.values()), dict(counts))
    print("k = 0", initial, "branch equality", threshold)
    print("Maximum k", max_k, "maximum m", max_m)
