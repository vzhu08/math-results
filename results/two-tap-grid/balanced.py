"""Private binary refinement. Clear off-block projector entries by intervals.

The simple greedy allocation needs no integer factorization. It optimizes
neither the moduli nor the real term norm. Use certificate.encode to replay.
"""
from math import gcd

from grid import (F, blocks, choose_roots, lcm, product, projector, unscaled)


def constraints(ps, roots, q):
    """Return divisors for products of the intervening integer links."""
    required = {}
    for p, a in zip(ps, roots):
        for i, row in enumerate(p):
            for j, x in enumerate(row):
                if not x:
                    continue
                t = x*q**(1+i % 2-j % 2)
                d = lcm(((q*t).denominator, (a*t).denominator))
                s, r = j//2, i//2
                if r < s or (r == s and d != 1):
                    raise ValueError("violated diagonal or triangular condition")
                if d > 1:
                    required[s, r] = lcm((d, required.get((s, r), 1)))
    return required


def distribute(count, required):
    """Extend one smallest modulus in each interval to clear its deficit."""
    moduli = [1]*count
    for s, r in sorted(required, key=lambda x: (x[1]-x[0], x[0])):
        d = required[s, r]
        deficit = d//gcd(d, product(moduli[s:r]))
        j = min(range(s, r), key=lambda i: moduli[i])
        moduli[j] *= deficit
    return moduli


def balanced(n, q):
    """Return terms, local moduli and actual links for dyadic q."""
    if (type(n) is not int or n < 2 or type(q) is not int or
            q < 2**(n//2) or q & (q-1)):
        raise ValueError("need n >= 2 and a dyadic q >= 2^floor(n/2)")
    k = n//2
    groups = list(choose_roots(blocks(n, k), True))
    roots = sum(groups, [])
    K = unscaled(groups)
    ps = [projector(K, roots, a) for a in roots]
    d = distribute(len(groups)-1, constraints(ps, roots, q))
    links = [max(1, (q*q+j//2)//j)*j for j in d]
    scales = [product(links[:i//2])*q**(i % 2) for i in range(n)]
    terms = [(1, F(a, q), [[x*scales[i]/scales[j] for j, x in enumerate(row)]
                             for i, row in enumerate(P)])
             for a, P in zip(roots, ps)]
    for i in range(k):
        j = 2*i+1
        T = [[F(0)]*n for _ in range(n)]
        T[j-1][j] = -F(2**(2*i+2), q*q)
        if j+1 < n:
            T[j+1][j] = 1-F(links[i], q*q)
        terms.append((0, 1, T))
    return terms, d, links
