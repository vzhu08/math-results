"""Private exact certificates for two-tap formulas. No external I/O."""
from fractions import Fraction as F
from math import gcd
from functools import reduce

from grid import lcm


def primitive(xs):
    """Return a primitive integer vector on a rational line."""
    d = lcm(x.denominator for x in xs)
    raw = [int(d*x) for x in xs]
    common = reduce(gcd, raw)
    if not common:
        raise ValueError("zero direction")
    return [v//common for v in raw]


def split(t, D):
    """Factor D times the term as a primitive pair, a column and a row."""
    a, b, M = t
    n = len(M)
    if not n or any(len(row) != n for row in M):
        raise ValueError("square matrix required")
    pivot = next(((i, j) for i in range(n) for j in range(n) if M[i][j]), None)
    if pivot is None:
        raise ValueError("zero term")
    i, j = pivot
    w = primitive([a, b])
    u = primitive([row[j] for row in M])
    z = 0 if a else 1
    scale = F(D*(a, b)[z], w[z]*u[i])
    v = [scale*x for x in M[i]]
    if any(x.denominator != 1 for x in v):
        raise ValueError("denominator does not clear term")
    v = list(map(int, v))
    for z, s in enumerate((a, b)):
        for r, row in enumerate(M):
            if any(D*s*x != w[z]*u[r]*v[c] for c, x in enumerate(row)):
                raise ValueError("term is not simple")
    return w, u, v


def verify(n, D, factors):
    """Check both integer slices and return squared Frobenius term norms."""
    if type(D) is not int or D < 1 or n < 2:
        raise ValueError("bad dimension or denominator")
    energy = []
    for w, u, v in factors:
        if len(w) != 2 or len(u) != n or len(v) != n:
            raise ValueError("bad factor length")
        if any(type(x) is not int for seq in (w, u, v) for x in seq):
            raise ValueError("integer factors required")
        size = F(1, D*D)
        for seq in (w, u, v):
            size *= sum(x*x for x in seq)
        if not size:
            raise ValueError("nonzero terms required")
        energy.append(size)
    for z in (0, 1):
        for i in range(n):
            for j in range(n):
                y = sum(w[z]*u[i]*v[j] for w, u, v in factors)
                if y != D*int(i == j+z):
                    raise ValueError("incorrect reconstruction")
    return energy


def encode(n, terms):
    """Compute the least common grid, factor each term and replay exactly."""
    terms = list(terms)
    D = lcm((t*x).denominator for a, b, M in terms
            for row in M for x in row for t in (a, b))
    factors = [split(term, D) for term in terms]
    return D, factors, verify(n, D, factors)
