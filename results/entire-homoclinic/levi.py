"""Check polynomial identities in the boundary estimate over exact rationals."""
from fractions import Fraction as Q
from itertools import product


def check(x, v):
    s = 1 + x*x
    d = 1 + v*v - x*x/2
    p = s*d
    px, pv = x*(2*d-s), 2*s*v
    a, b, c = 2*d-s-4*x*x, 4*x*v, 2*s
    assert p == 1+v*v+x*x/2+x*x*v*v-x**4/2
    assert px == x+2*x*v*v-2*x**3 and pv == 2*v+2*x*x*v
    assert a == 1+2*v*v-6*x*x and b == 4*x*v and c == 2+2*x*x
    assert a+c == 3+2*v*v-4*x*x
    coeff = 2*s * (2*s*s*(1-d)+4*d*s*(v*v-x*x)+4*d*d*x*x-16*x*x*v*v*d)
    assert coeff == c*px*px-2*b*px*pv+a*pv*pv
    for k in (1, 2, 10**6):
        det = (a+k*px*px)*(c+k*pv*pv)-(b+k*px*pv)**2
        assert det == a*c-b*b+k*coeff
        if k == 10**6 and d >= 0:
            assert a+c+k*(px*px+pv*pv) >= Q(1, 2)
            if d <= Q(1, 40):
                assert coeff >= 3*s**3
                assert det >= 2*k*s**3
                assert a+c+k*(px*px+pv*pv) <= 4*k*s**3


if __name__ == "__main__":
    # Degree at most twelve in either variable before cancellation.
    grid = [Q(i, 2) for i in range(-8, 9)]
    for x, v in product(grid, repeat=2):
        check(x, v)
    # Further point checks around both ends of the thin transition.
    for n in range(1, 10):
        x, v = 2, 1
        for _ in range(n):
            x, v = 3*x+4*v, 2*x+3*v
        for e in [0, Q(1, 100*v)]:
            check(Q(x), Q(v)+e)
    print("All derivative, determinant and trace identities passed.")
