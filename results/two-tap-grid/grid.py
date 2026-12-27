"""Private two-tap formulas, under IP hold. Integer and rational arithmetic."""
from fractions import Fraction as F
from functools import reduce
from math import gcd


def product(xs):
    return reduce(lambda u, v: u*v, xs, 1)


def lcm(xs):
    return reduce(lambda u, v: u*v//gcd(u, v), xs, 1)


def blocks(n, k):
    """k nonsingletons, plus a terminal zero when possible."""
    if not (n >= 2 and 1 <= k <= n//2):
        raise ValueError("require 1 <= k <= floor(n/2)")
    if n == 2*k:
        return [2]*k
    size, r = divmod(n-1, k)
    return [size+1]*r+[size]*(k-r)+[1]


def choose_roots(sizes, binary):
    """Give each block distinct integers summing to zero, disjoint globally."""
    start = 1
    for d in sizes:
        if d == 1:
            yield [0]
        elif binary:
            if d != 2:
                raise ValueError("binary mode uses pairs")
            yield [2**start, -2**start]
            start += 1
        else:
            a = []
            if d % 2:
                a = [start, start+1, -2*start-1]
                start = 2*start+2
            for _ in range((d-len(a))//2):
                a += [start, -start]
                start += 1
            yield a


def polynomial(roots):
    """Monic polynomial, coefficients in ascending order."""
    c = [1]
    for x in roots:
        c = [a-x*b for a, b in zip([0]+c, c+[0])]
    return c


def unscaled(groups):
    n = sum(map(len, groups))
    K = [[int(i == j+1) for j in range(n)] for i in range(n)]
    offset = 0
    for roots in groups:
        last = offset+len(roots)-1
        for j, c in enumerate(polynomial(roots)[:-1]):
            K[offset+j][last] = -c
        offset = last+1
    return K


def projector(K, roots, a):
    """Lagrange projector for a simple split spectrum, using exact arithmetic."""
    n = len(K)
    Y = [[int(i == j) for j in range(n)] for i in range(n)]
    nonzeros = [[(j, v) for j, v in enumerate(row) if v] for row in K]
    for b in roots:
        if b == a:
            continue
        Y = [[sum(x*Y[t][j] for t, x in row)-b*Y[i][j]
              for j in range(n)] for i, row in enumerate(nonzeros)]
    d = product(a-b for b in roots if a != b)
    return [[F(x, d) for x in row] for row in Y]


def _terms(groups, q, binary=False):
    """Yield (slope, rank-one matrix) pairs defining both slices."""
    roots = sum(groups, [])
    if (type(q) is not int or q < 1 or len(set(roots)) != len(roots) or
            any(sum(g) != 0 or not g for g in groups)):
        raise ValueError("require q >= 1 and disjoint, centered, simple roots")
    K = unscaled(groups)
    ps = [projector(K, roots, a) for a in roots]
    bridge = q*q
    if binary:
        if q & (q-1) or groups != list(choose_roots(blocks(len(K), len(K)//2), True)):
            raise ValueError("binary mode requires prescribed pairs and a power of two")
        M = lcm(v.denominator for p in ps for row in p for v in row)
        if q*q < M:
            raise ValueError("q squared below rounding threshold")
        bridge = ((q*q+M//2)//M)*M
    h = [(bridge**(i//2))*q**(i % 2) if binary else q**i
         for i in range(len(roots))]
    for a, p in zip(roots, ps):
        yield F(a, q), [[x*h[i]/h[j] for j, x in enumerate(row)]
                        for i, row in enumerate(p)]


def formula(n, k, q, binary=False):
    """Return n+k triples (a,b,M) for the main terms and small corrections."""
    if any(type(x) is not int for x in (n, k, q)):
        raise ValueError("n, k and q must be integers")
    sizes = blocks(n, k)
    if binary and (k != n//2 or q < 2**k):
        raise ValueError("binary mode requires all pairs and q >= 2^floor(n/2)")
    groups = list(choose_roots(sizes, binary))
    main = [(1, slope, P) for slope, P in _terms(groups, q, binary)]
    corrections = []
    for j in range(n):
        errors = [int(i == j+1) - sum(b*M[i][j] for _, b, M in main)
                  for i in range(n)]
        if any(errors):
            T = [[F(0) for _ in range(n)] for _ in range(n)]
            for i, value in enumerate(errors):
                T[i][j] = value
            corrections.append((0, 1, T))
    return main+corrections
