"""Exact finite checks for group occupancy on a five-label alphabet."""
from fractions import Fraction as F
from random import Random
from math import factorial


def comb(n, t):
    return factorial(n)//(factorial(t)*factorial(n-t))


def count(x):
    return bin(x).count("1")


def abs2(z):
    return z[0]*z[0]+z[1]*z[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def step(law, row):
    out = [0]*len(law)
    for x, a in enumerate(law):
        for y, b in row.items():
            out[x | y] += a*b
    return out


def audit(seed):
    rng = Random(seed)
    B = 1 + seed % 4
    n = 2 + seed % 17
    m = 5
    L = 1 << m
    rows = []
    for j in range(n):
        r = {e: rng.randrange(5) for e in range(L) if count(e) <= B}
        r[0] += 1
        rows.append(r)
    law = [1] + [0]*(L-1)
    for r in rows:
        law = step(law, r)
    # |w_i| <= 1/(100 B). Use integer numerators for a common factor.
    d = 500*B
    weights = [(d+rng.randint(-3, 3), rng.randint(-4, 4)) for i in range(m)]
    vals = [(d**m, 0)]
    for s in range(1, L):
        i = (s & -s).bit_length()-1
        a = mul(vals[s ^ (1 << i)], weights[i])
        assert a[0] % d == a[1] % d == 0
        vals.append((a[0]//d, a[1]//d))
    tested = 0
    for s in range(L):
        z = tuple(sum(a*vals[s & ~x][j] for x, a in enumerate(law)) for j in range(2))
        assert abs2(z)
        for i in range(m):
            b = 1 << i
            if b & s:
                continue
            v = tuple(sum(a*vals[s & ~x][j] for x, a in enumerate(law) if not (x & b))
                      for j in range(2))
            rho = F(1)
            for r in rows:
                rho *= 1-F(sum(a for e, a in r.items() if e & b), 2*sum(r.values()))
            assert abs2(v) <= abs2(z)*rho**2
            tested += 1
    # For iid rows recover each order of the exact vacancy variance.
    r = rows[0]
    law = [1] + [0]*(L-1)
    for _ in range(n):
        law = step(law, r)
    mu = F(sum(a*count(x) for x, a in enumerate(law)), sum(law))
    var = F(sum(a*count(x)**2 for x, a in enumerate(law)), sum(law))-mu**2

    def avoid(mask):
        return F(sum(a for e, a in r.items() if not (e & mask)), sum(r.values()))

    v = [0]*(n+1)
    for i in range(m):
        for j in range(m):
            b = avoid(1 << i)*avoid(1 << j)
            c = avoid((1 << i) | (1 << j))-b
            for t in range(1, n+1):
                v[t] += comb(n, t) * b**(n-t)*c**t
    assert min(v) >= 0 and sum(v) == var
    return tested, n


if __name__ == "__main__":
    print("tilted ratios, variance orders", tuple(map(sum, zip(*(audit(i) for i in range(64))))))
