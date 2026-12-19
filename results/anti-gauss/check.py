"""Exact endpoint checks via the monic recurrence, independent of root finding."""
from fractions import Fraction as F


def jet(n, a, b, x):
    """Return p_n, p'_n, Q and Q' at x. Q doubles the final subdiagonal."""
    s = a + b
    pm, dm, p, dp = F(1), F(0), x - (b - a) / (s + 2), F(1)
    for k in range(1, n + 1):
        d = 2 * k + s
        ak = (b*b - a*a) / (d * (d + 2))
        bk = 4*k*(k+a)*(k+b)*(k+s) / (d*d * (d*d - 1))
        if k == n:
            return p, dp, (x-ak)*p - 2*bk*pm, p + (x-ak)*dp - 2*bk*dm
        pm, dm, p, dp = p, dp, (x-ak)*p - bk*pm, p + (x-ak)*dp - bk*dm


def check(n, a, b):
    s = a + b
    d = 2*n + s
    p, dp, q, dq = jet(n, a, b, F(-1))
    f = (2*b + 1)*n*(n+s+1) + (b+1)*s*(s+1)/2
    assert f > 0 and q/p == -4*f/(d*(d+1)*(d+2))
    assert -dp/p == n*(n+s+1)/(2*(b+1))
    if (a, b) == (F(3, 2), F(-1, 2)):
        h = (2*n*n + 4*n + 1)*(2*n + 1)*(2*n + 3)
        assert -dq/q == n*(n+2) + h
        assert h >= 8*n**4
    for x in (F(-2, 3), F(0), F(3, 7), F(1)):
        p, dp, q, _ = jet(n, a, b, x)
        an = (b*b - a*a) / (d*(d+2))
        coef = (s+1)*x/(d+1) - an + 2*n*(a-b)/(d*(d+1))
        assert q == coef*p - 2*(1-x*x)*dp/(d+1)


if __name__ == "__main__":
    cases = [(F(3, 2), F(-1, 2)), (F(4, 5), F(-1, 2)),
             (F(0), F(0)), (F(-1, 4), F(1, 6)), (F(5), F(2))]
    for pair in cases:
        for a, b in (pair, pair[::-1]):
            for n in [*range(1, 17), 32, 64, 128]:
                check(n, a, b)
    print("190 exact recurrence checks passed (including reflections).")
