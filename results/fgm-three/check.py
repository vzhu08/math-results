"""Exact corner certificates for the horizon-three interpolation inequality."""

from fractions import Fraction as Q
from itertools import product


def check(a, b):
    w = [9, 23, 49, 19]
    f = [[0, 26, 9, 0], [8, 0, 84, 0], [8, 14, 0, 181], [10, 29, 61, 0]]
    d = [[1, 0, 0, 0], [1, 1, 0, 0], [1, 1+a, 1, 0], [1, 1+a+a*b, 1+b, 1]]
    c = sum(d[3])
    ix = range(4)
    assert sum(w) == 100
    for i in ix:
        assert w[i] + sum(f[j][i] for j in ix) == sum(f[i]) + 100*(i == 3)
    m = [[w[i]*d[i][j] + sum(f[k][i]*(d[i][j]-d[k][j]) for k in ix)
          for j in ix] for i in ix]
    h = [[100*(m[i][j]+m[j][i])-c*w[i]*w[j] for j in ix] for i in ix]
    r = list(map(sum, h))
    assert sum(r) == 10000*c
    for i in ix:
        h[i][i] -= r[i]
    x, y, z = h[0][:3]
    u, v = h[1][1:3]
    p = h[2][2]
    minors = [x, x*u-y*y, x*u*p+2*y*z*v-x*v*v-u*z*z-p*y*y]
    print(a, b, [int(t) for t in r + minors])
    assert min(r + minors) > 0


if __name__ == "__main__":
    for a, b in product([Q(281,1000), Q(283,1000)], [Q(433,1000), Q(435,1000)]):
        check(a, b)


def check_momenta():
    lo = hi = Q(1)
    for i, (lower, upper) in enumerate([(16180, 16181), (21934, 21937), (27495, 27501)]):
        left, right = Q(lower, 10000), Q(upper, 10000)
        assert left**2 - left < lo**2 <= hi**2 < right**2 - right
        if i:
            minimum, maximum = [(281, 283), (433, 435)][i-1]
            assert Q(minimum, 1000) < (lo-1)/right <= (hi-1)/left < Q(maximum, 1000)
        lo, hi = left, right


if __name__ == "__main__":
    check_momenta()
    print("FGM enclosures and all corner signs passed")
