"""Exact order-degree frontier for the absolute-gap permutation sequence."""
import hashlib
import json
from functools import reduce
from itertools import permutations
from math import comb
from pathlib import Path
import sys

from flint import nmod_mat
from check import S, T, Z, convert, operators, system, t
from compare import terms


def adjacent(directory):
    # P_j(n) obtained by shifting P_j(X-j) back.
    a = operators(directory)
    p = [sum((v[24-j]*Z([j, 1])**k for k, v in enumerate(a)), Z())
         for j in range(25)]
    shifted = [Z()] + [v(1+T) for v in p]
    g = shifted[-1]
    assert p[0].degree() == 64 and g.degree() == 59
    assert p[-1].gcd(g).degree() == 0
    for v, w in zip(p+[Z()], shifted):
        assert not ((v*shifted[24]-w*p[24]) % g)
    print("Adjacent cancellation modulo P24(n+1) of degree 59")


def det(a):
    out = Z()
    for perm in permutations(range(5)):
        inv = sum(i > j for k, i in enumerate(perm) for j in perm[k+1:])
        term = Z([(-1)**inv])
        for row, j in zip(a, perm):
            term *= row[j]
        out += term
    return out


def fifth():
    base, matrix = system()
    # Clear denominators without any data from the recurrence.
    d = 2*t**3*(t-1)**2*(t+1)*(t**2+1)**2*(t**2+2*t-1)
    D = convert(d)
    weights_at_infinity = [-1, 1, -1, -1, -1, -1]
    for i, w in enumerate(weights_at_infinity):
        for j, bound in enumerate(weights_at_infinity):
            x = S.cancel(matrix[i, j])
            if x != 0:
                assert w + S.degree(S.numer(x), t) - S.degree(S.denom(x), t) <= bound
    rows = [[convert(S.cancel(d*x)) for x in base]]
    assert all(v.degree() <= D.degree()+w
               for v, w in zip(rows[0], weights_at_infinity))
    m = [[convert(S.cancel(d*x)) for x in row] for row in matrix.tolist()]
    for k in range(1, 6):
        v = rows[-1]
        rows.append([T*D*y.derivative() - k*T*D.derivative()*y
                     + sum(v[i]*m[i][j] for i in range(6))
                     for j, y in enumerate(v)])
    weights = [(-1)**i*det(rows[:i]+rows[i+1:]) for i in range(6)]
    r = [sum(w*x for w, x in zip(weights, col)) for col in zip(*rows)]
    assert not any(r[:5])
    a = [w*D**(i+1) for i, w in enumerate(weights)] + [r[5]]
    common = reduce(lambda u, v: u.gcd(v), a)
    assert common and not any(v % common for v in a)
    a = [v//common for v in a]
    if a[0][0] > 0:
        a = [-v for v in a]
    assert a[5] and max(v.degree() for v in a[:6]) == 82
    assert a[-1].degree() == 80
    print("Primitive equation order 5, width 82, forcing degree 80")
    # Recover Q_j(n) from the coefficient of t^(82-j) at theta=n+j.
    q = [[sum(int(a[k][82-j])*comb(k, i)*j**(k-i)
              for k in range(i, 6)) for i in range(6)] for j in range(83)]
    print("Last row", q[-1], "forcing at 1", a[-1](1))
    raw = (json.dumps(q, indent=1)+"\n").encode()
    print("Auxiliary SHA256", hashlib.sha256(raw).hexdigest())
    assert hashlib.sha256(raw).hexdigest() == (
        "ef64682cc7293b8725ec3a73accc98474747f657f53d25fbd22573e4339e17d5")


# Maximal excluded pairs with r >= 24 and d >= 5.
MINORS = [(24, 63, 51494), (25, 33, 31639), (26, 23, 46428),
          (27, 18, 61925), (28, 15, 6629), (29, 13, 14985),
          (30, 12, 20113), (31, 11, 19561), (32, 10, 64506),
          (34, 9, 20550), (37, 8, 35585), (42, 7, 48178),
          (52, 6, 55081), (81, 5, 45483)]


# First pairs of positive dimension above degree five, besides (24,64).
ANCHORS = [(25, 34, 46427), (26, 24, 47086), (27, 19, 19863),
           (28, 16, 27105), (29, 14, 18116), (30, 13, 2538),
           (31, 12, 3614), (32, 11, 63915), (33, 10, 20008),
           (35, 9, 49665), (38, 8, 54476), (43, 7, 26154),
           (53, 6, 54358)]


def lower():
    prime = 65521
    data = [v % prime for v in terms(1624)]
    for r, d, expected in MINORS + ANCHORS:
        h = max(0, (r-23)*(d-4)-59)
        n = (r+1)*(d+1)-h

        def row(i):
            powers = [pow(i, k, prime) for k in range(d+1)]
            return [v*data[i+j] % prime for j in range(r+1)
                    for k, v in enumerate(powers) if j >= h or k != d]

        m = nmod_mat([row(i) for i in range(1, n+1)], prime)
        value = int(m.det())
        print(r, d, value)
        assert value == expected != 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    adjacent(Path(sys.argv[1]))
    fifth()
    lower()
