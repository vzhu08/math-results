"""Held local construction at the radix minimum, with unequal corrections.

Indices are zero-based. A term (a, b, M) has slices (a*M, b*M).
The first n terms are the large ones, followed by the endpoint correction.
All subsequent corrections enjoy the extra power of the radix.
"""
from math import factorial

from grid import F, polynomial, projector


def first_missing(base):
    """Smallest prime not inverted in Z[1/base]."""
    if type(base) is not int or base < 2:
        raise ValueError("radix must be an integer at least two")
    d = 2
    while True:
        if base % d and all(d % j for j in range(2, d)):
            return d
        d += 1


def zeros(n):
    return [[F(0)]*n for _ in range(n)]


def ceiling_power(base, target):
    power = 1
    while power < target:
        power *= base
    return power


def critical(N, q):
    """Floor of the critical point of the shifted product in (-q, 0)."""
    lo, hi = -q, 0
    while hi-lo > 1:
        mid = (lo+hi)//2
        # Product and derivative at mid, by the product rule.
        value, slope = 1, 0
        for i in range(N):
            z = mid+i*q
            value, slope = value*z, slope*z+value
        if slope <= 0:
            lo = mid
        else:
            hi = mid
    return lo


def pair(base, q):
    roots = [F(q % 2 + sign*q*base, 2*q*q) for sign in (1, -1)]
    x, y = roots
    K = [[0, -x*y], [1, x+y]]
    return [(1, w, projector(K, roots, w)) for w in roots] + [
        (0, 1, [[0, x*y], [0, -x-y]])]


def matvec(K, x):
    return [sum(a*b for a, b in zip(row, x)) for row in K]


def columns(roots, p, mu):
    """Columns of W^{-1} K W, computed by forward substitution."""
    N = len(roots)
    K = zeros(N)
    for j in range(0, N, p):
        for r, c in enumerate(reversed(polynomial(roots[j:j+p])[:-1])):
            K[j+r][j] = -c
    for i in range(1, N):
        K[i-1][i] = mu if i % p == 0 else F(1)
    W = zeros(N)
    W[-1][-1] = F(1)
    images = zeros(N)
    for j in reversed(range(N)):
        y = matvec(K, [row[j] for row in W])
        images[j] = y
        if j:
            for i in range(j, N):
                W[i][j-1] = y[i]
            W[j-1][j-1] = F(1)
    for y in images:
        for i in range(N):
            y[i] -= sum(W[i][j]*y[j] for j in range(i))
    return images


def simple_projector(cols, x):
    """Rank-one projector from two triangular eigenvector recurrences."""
    N = len(cols)
    r, ell = [F(1)], [F(0)]*N
    ell[-1] = F(1)
    for i in range(N-1):
        a = x*r[i] - sum(cols[j][i]*r[j] for j in range(i+1))
        r.append(a/cols[i+1][i])
    for j in reversed(range(1, N)):
        a = x*ell[j] - sum(cols[j][i]*ell[i] for i in range(j, N))
        ell[j-1] = a/cols[j][j-1]
    if (sum(col[-1]*v for col, v in zip(cols, r)) != x*r[-1] or
            sum(u*v for u, v in zip(cols[0], ell)) != x*ell[0]):
        raise ValueError("eigenvector residual")
    s = sum(u*v for u, v in zip(r, ell))
    return [[u*v/s for v in ell] for u in r]


def family(n, base, scale, extra=0):
    """Return terms and actual q. Raise the scale if an endpoint vanishes."""
    if any(type(z) is not int for z in (n, scale, extra)):
        raise ValueError("integer parameters required")
    if n < 2 or scale < 1 or extra < 0:
        raise ValueError("require n >= 2, scale >= 1, extra >= 0")
    p = first_missing(base)
    q = base**scale
    if n == 2:
        return pair(base, q), q
    N = n-1
    M = factorial(N-1)
    H = ceiling_power(base, M)
    while True:
        a = critical(N, q)
        roots = [a+i*q for i in range(N)]
        if 0 not in roots:
            step = F(M, H*q**(N+1)*base**extra)
            cols = columns(roots, p, round(1/step)*step)
            c = [F(1)]+[-v for v in cols[0]]
            if c[-1]:
                break
        q *= base
    terms = []
    for x in roots:
        T = zeros(n)
        for i, row in enumerate(simple_projector(cols, x)):
            T[i+1][:N] = row
        terms.append((x, 1, T))
    unit = ceiling_power(base, q*q*max(map(abs, c)))
    w = F(round(unit/c[-1]), unit)
    main, last = zeros(n), zeros(n)
    for i in range(n):
        main[i][0] = c[i]
        main[i][N] = w*c[i]
        last[i][N] = F(i == N)-w*c[i]
    terms.extend([(1, 0, main), (1, 0, last)])
    for j in range(p, N, p):
        T = zeros(n)
        for i in range(N):
            T[i+1][j] = F(i+1 == j)-cols[j][i]
        terms.append((1, 0, T))
    return terms, q
