"""Exact sign counts and coupling checks for CHARGING.md and ENTRANCE.md.

Run with Python >=3.8. No simulation and no external packages.
"""
from math import comb


def odd(x):
    return x // (x & -x) if x else 0


def counts(t, x):
    if not t:
        return int(x == 0), int(abs(x) == 1)
    power = 3 ** (t - 1)
    low = counts(t - 1, odd(x - power))
    high = counts(t - 1, odd(x + power))
    return low[0] + high[0], low[1] + high[1]


def crossings():
    assert counts(14, -4719751) == (2642, 6359)
    a = 3**142 - 2**210 * 65537
    assert abs(a) < 3**142 and a % 2 and a % 3
    zero = unit = 0
    for r in range(1, 11):
        for d in (1, 2):
            multiplicity = comb(140 - r + d, 66 + r)
            p, q = counts(r, 3**r - 2**d * 65537)
            zero += multiplicity * p
            unit += multiplicity * q
    tail = 2**10 * sum(comb(131, j) for j in range(77, 132))
    assert 10**6 * unit // (zero + tail) == 10228241
    print("m=14 exact counts", counts(14, -4719751))
    print("m=142 unit lower, zero upper", unit, zero + tail)


def v2(x):
    assert x
    return (x & -x).bit_length() - 1


def depth(x):
    assert x > 1 and x % 2
    return max(v2(x - 1), v2(x + 1))


def visit(x, y, m, trail, total):
    if len(trail) < m:
        for sign in (-1, 1):
            raw = 3 * y + sign
            k = v2(raw)
            visit(x, odd(raw), m, trail + [(y, sign, k)], total + k)
        return
    if y == 1 or depth(y) <= depth(trail[-1][0]):
        return
    sigma = 1 if y % 4 == 1 else -1
    a = x * 3**m - (y - sigma) * 2**total
    assert v2(x * 3**m - a) == total + depth(y)
    r = m
    while r and a % 3 == 0:
        a //= 3
        r -= 1
    cases[int(r == 0) + int(r < m)] += 1
    for _, sign, k in trail:
        if r:
            raw = a + sign * 3 ** (r - 1)
            r -= 1
        else:
            assert abs(a) > 1
            raw = 3 * a + sign
        assert v2(raw) == k
        a = odd(raw)
    assert a == sigma


if __name__ == "__main__":
    crossings()
    cases = [0, 0, 0]
    for length in range(1, 10):
        for start in range(3, 302, 2):
            visit(start, start, length, [], 0)
    assert min(cases) > 0
    print("Rational, mixed, integer entrances checked", cases)
