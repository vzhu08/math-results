"""Check the rational data used in the A110128 minimality proof."""
from math import comb
from pathlib import Path
import sys

from check import S, Z, operators, system, t


def jets(a, n):
    """Taylor coefficients of a matrix about the ordinary point 2."""
    a = a.applyfunc(S.cancel)
    out = []
    for j in range(n):
        out.append(a.subs(t, 2))
        a = a.diff(t)/(j+1)
    return out


def span(base, mat):
    v = jets(base[:, :5], 5)
    m = jets(mat[:5, :5], 4)
    rows = [v[0]]
    while len(v) > 1:
        v = [2*(i+1)*v[i+1] + i*v[i] + sum(
            (v[j]*m[i-j] for j in range(i+1)), S.zeros(1, 5))
             for i in range(len(v)-1)]
        rows.append(v[0])
    det = S.Matrix.vstack(*rows).det()
    print("Cyclicity determinant", det)
    assert det == S.Rational(5148097419292702729929, 30732800000000000000)


def entries(mat):
    assert mat.is_upper
    assert mat[1, 2] == 0
    d = t**2*(t**2+1)**2
    b = (2*t**2+1)/d
    f = t**2+2*t-1
    checks = [
        (mat[0, 0], f*(2*t**3+3*t**2+1)/d),
        (mat[1, 1], 2/t**2 - b*(t**4+t**2+4)),
        (mat[1, 3], 2*b),
        (mat[2, 2], -f/(t*(t-1)**2)),
        (mat[3, 3], 2/t**2),
        (mat[4, 4], -1/t**2),
        (mat[4, 5], -2/(t**2-1)),
        (mat[0, 2]/t, -2*t/(t**2+1)+4*(t+1)/f+1/(t+1)-1/(t-1)-2/t)]
    assert all(S.cancel(x-y) == 0 for x, y in checks)


def primitive(directory):
    coeff = operators(directory)
    # coeff[k][24-j] is the coefficient of X^k in P_j(X-j).
    gcd = Z()
    for j in range(25):
        g = Z([sum(p[24-j]*comb(k, i)*j**(k-i)
                   for k, p in enumerate(coeff) if k >= i) for i in range(65)])
        if j == 24:
            assert g != 0
        gcd = g.gcd(gcd)
    print("Polynomial gcd", gcd)
    assert gcd.degree() == 0
    x = Z([0, 1])
    assert coeff[64] == -31850496*x**9*(x*x+1)**4*(x-1)**3*(x+1)**2*(x*x+2*x-1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    a, m = system()
    entries(m)
    span(a, m)
    primitive(Path(sys.argv[1]))
