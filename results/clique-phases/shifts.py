"""Test the finite-direction formula with exact arithmetic, independent of the proof."""

from check import counts, pairs, ordinary, fac, Q, falling
from collections import defaultdict


def finite(r, s, n):
    # Choose the r-subset class by class and track pairs in occupied classes.
    def choose(n, k):
        return falling(n, k) // fac(k)
    z = {(0, 0): 1}
    for i in range(s):
        d = defaultdict(int)
        size = n // s + (i < n % s)
        for (j, m), ways in z.items():
            for u in range(min(size, r-j)+1):
                d[j+u, m+pairs(u)] += ways * choose(size, u)
        z = d
    h = {m: w for (j, m), w in z.items() if j == r}
    assert sum(h.values()) == choose(n, r)
    return h


def delta(r, s, n):
    def row(t):
        h = finite(r, t, n) if n else counts(r, t, ordinary, pairs)
        return [Q(h.get(j, 0), sum(h.values())) for j in range(1, pairs(r)+1)]
    return [x-y for x, y in zip(row(s), row(s-1))]


def bracket(poly, bits=45):
    assert poly[0] > 0 > sum(poly)
    a, b = Q(0), Q(1)
    for _ in range(bits):
        p = (a+b)/2
        y = 0
        for c in reversed(poly):
            y = y*p+c
        if y > 0:
            a = p
        else:
            b = p
    return a, b


if __name__ == '__main__':
    checks = 0
    for r in range(4, 9):
        s, upper = r, Q(1)
        while True:
            poly = delta(r, s, None)
            if poly[0] <= 0:
                break
            lo, hi = bracket(poly)
            assert hi < upper
            upper = lo
            bounds = [bracket(delta(r, s, n)) for n in (10**5+3, 2*10**5+3)]
            assert bounds[0][1] < bounds[1][0] and bounds[1][1] < lo
            checks += 1
            if r == 4:
                print("s =", s, "limiting and finite root brackets",
                      (float(lo), float(hi)), [tuple(map(float, x)) for x in bounds])
            s += 1
    print("Strictly ordered brackets:", checks)
