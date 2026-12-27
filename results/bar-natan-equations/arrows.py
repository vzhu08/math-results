"""Compare both unprojected arrow equations by direct multiplication.

The generator order is A,B,C,H,P,Q. Scalars x,y and arrows all have
degree one. Coefficients in each product come from exact PBW sorting.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache

from check import D, F, G, Jet, log_unit, E, recover, s, t

DEG = 7
# Each triple encodes (sign, new scalar, remaining arrow).
S = ((1, "x", "Q"), (-1, "y", "P"))
BRACKETS = {
    "BA": ((1, "x", "B"), (-1, "y", "A"), (1, "x", "H"), (-1, "y", "C")),
    "QA": S,
    "PB": tuple((-a, v, g) for a, v, g in S),
    "QP": tuple((-a, v, g) for a, v, g in S),
}


def clean(poly):
    return {k: a for k, a in poly.items() if a}


@lru_cache(maxsize=None)
def order(word):
    for j in range(len(word) - 1):
        if word[j] <= word[j + 1]:
            continue
        left, pair, right = word[:j], word[j:j + 2], word[j + 2:]
        r = defaultdict(int, order(left + pair[::-1] + right))
        for sign, v, g in BRACKETS.get(pair, ()):
            for (k, l, w), a in order(left + g + right).items():
                r[k + (v == "x"), l + (v == "y"), w] += sign * a
        return clean(r)
    return {(0, 0, word): 1}


def mul(a, b):
    result = defaultdict(int)
    for (i, j, w), p in a.items():
        for (k, l, v), q in b.items():
            if i + j + k + l + len(w) + len(v) > DEG:
                continue
            for (m, n, z), r in order(w + v).items():
                result[i + k + m, j + l + n, z] += p * q * r
    return clean(result)


def exp_arrow(a):
    acc = defaultdict(int)
    term = {(0, 0, ""): Q(1)}
    for n in range(DEG + 1):
        for k, c in term.items():
            acc[k] += c
        term = {k: Q(c, n + 1) for k, c in mul(term, a).items()}
    return clean(acc)


def lhs(f, h):
    xy = {(i, j, "A"): a for (i, j), a in f.through(DEG - 2).items()}
    xy.update({(i, j, "B"): a for (i, j), a in h.through(DEG - 2).items()})
    return exp_arrow(xy)


def compare(f, h, balanced):
    a = lhs(f, h)
    b = lhs(h.swap(), f.swap())
    p = {(0, 0, "P"): 1}
    q = {(0, 0, "Q"): 1}
    assert mul(a, exp_arrow({**p, **q})) == mul(mul(exp_arrow(p), exp_arrow(q)), a)
    twist = mul(b, exp_arrow({(0, 0, g): Q(1, 2) for g in "AB"}))
    target = mul(exp_arrow({(0, 0, "A"): 1}), a)
    assert (twist == target) == balanced
    if not balanced:
        diff = {k for k in twist.keys() | target.keys() if twist.get(k, 0) != target.get(k, 0)}
        first = min(i + j + len(w) for i, j, w in diff)
        assert first == 3
        central = {(i, j, w): twist.get((i, j, w), 0) - target.get((i, j, w), 0)
                   for i, j, w in diff if i + j == 2 and w in ("C", "H")}
        assert central == {(1, 1, "C"): Q(1, 48), (0, 2, "C"): Q(1, 48),
                           (2, 0, "H"): -Q(1, 48), (1, 1, "H"): -Q(1, 48)}
        print("First unbalanced twist discrepancy", first)


if __name__ == "__main__":
    # Work to the required precision without using any source polynomial.
    u = Jet()
    for degree in range(1, DEG):
        u -= 2 * (F * D(u) + G * D(u + t) - 1).through(degree)
    # Division by s requires the antidiagonal identity at all stored degrees.
    base = -log_unit(E(t))
    k = (u - base.through(DEG - 1)).over_sum()
    compare(*recover(base + s * k), True)
    compare(*recover(base), False)
    print("Two balanced identities, two comparisons on K=0, degree", DEG)
