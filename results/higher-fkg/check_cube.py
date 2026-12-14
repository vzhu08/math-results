"""Integer certificate for the cube and independent checks of the bias argument."""

from fractions import Fraction
from itertools import permutations, product
from math import log


EDGES = [(i, i | bit) for i in range(8) for bit in (1, 2, 4) if not i & bit]
ROWS = [
    (312, [(3, 7)]),
    (75, [(0, 1), (0, 2)]),
    (69, [(0, 1), (1, 3)]),
    (711, [(0, 1), (2, 3)]),
    (195, [(0, 1), (6, 7)]),
    (156, [(1, 3), (2, 3)]),
    (117, [(1, 3), (4, 6)]),
    (624, [(1, 3), (5, 7)]),
]


def perm(i, p):
    return sum(p[j] for j in range(3) if i & (1 << j))


def check_lift():
    n = (15, 11, 11, 13, 11, 13, 13, 13)
    assert sum(n) == 100
    m = [[0]*12 for _ in EDGES]
    for weight, edges in ROWS:
        for p in permutations((1, 2, 4)):
            ids = [EDGES.index((perm(i, p), perm(j, p))) for i, j in edges]
            for i, j in product(ids, repeat=2):
                m[i][j] += weight
    f = [[int(i == b)-int(i == a) for a, b in EDGES] for i in range(8)]
    for i, j in product(range(8), repeat=2):
        val = sum(f[i][a]*m[a][b]*f[j][b] for a, b in product(range(12), repeat=2))
        assert val == 6*((100*n[i] if i == j else 0)-n[i]*n[j])
    # Positive pivots of the symmetric integer lift.
    a = [list(map(Fraction, row)) for row in m]
    for i in range(12):
        assert a[i][i] > 0
        for j in range(i+1, 12):
            k = a[j][i]/a[i][i]
            a[j] = [u-k*v for u, v in zip(a[j], a[i])]
    ep = Fraction(1, 10**12)
    q = [Fraction(j, 100)*(1-ep) for j in n]
    q[7] += ep
    b = sum(q[i] for i in (1, 3, 5, 7))
    w = q[3]+q[7]
    delta = 2*(q[7]-b*w)
    assert delta == Fraction(74, 100)*ep*(1-ep)
    assert w-b*b >= Fraction(1, 100)
    assert Fraction(1, 200)**3 > 288*ep*32
    assert Fraction(27, 10)**30 > 2/ep
    print("64 covariance entries, 12 positive pivots, strict perturbation gap")


def bellman(p, a, b, c):
    def prob(mask):
        return sum(x for i, x in enumerate(p) if mask >> i & 1)
    u, v, w, t = map(prob, (a & b, a & c, b & c, a & b & c))
    b, c = prob(b), prob(c)
    if not b*c:
        return 0.0
    z = (u/b)*(w-b*c)
    def penalty(d):
        return d*(log(d)-log(b*c)/4-2) if d else 0.0
    return z**3+288*(penalty(t-c*u)+penalty(t-b*v))


def check_interpolation():
    # Dyadic parameters make all moments exact. Logs use binary64.
    funcs = [v for v in range(256)
             if all(not (v >> i & 1) or (v >> j & 1) for i, j in EDGES)]
    assert len(funcs) == 20
    def law(x):
        return [a*b*c for c, b, a in product((0.75, 0.25), (0.375, 0.625), (1-x, x))]
    params = [0, 0.125, 0.25, 0.5, 0.75, 0.875, 1]
    rows = [law(x) for x in params]
    count = 0
    for f in product(funcs, repeat=3):
        vals = [bellman(row, *f) for row in rows]
        assert max(vals) <= 1e-9
        slopes = [(y-x)/(b-a) for x, y, a, b in
                  zip(vals, vals[1:], params, params[1:])]
        assert all(x <= y+1e-8 for x, y in zip(slopes, slopes[1:]))
        count += 1
    print(count, "triples with a seven-point interpolation check")


if __name__ == "__main__":
    check_lift()
    check_interpolation()
