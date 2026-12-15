"""Check the reflection and regenerate both tables from the signed shifts."""
from hashlib import sha256
from pathlib import Path
import re
import sys

import sympy as S


def tables(model, n):
    # State (i,j,k) is a ballot prefix. Store total and three last factors.
    def layer():
        return [[(0, 0, 0, 0)]*(n+1) for _ in range(n+1)]

    if model == "G":
        def add(x, y, b):
            return y[0] + x[b] - y[b]
    else:
        def add(x, y, b):
            return x[0] - x[b] + y[b]

    prev, older = layer(), layer()
    for i in range(n+1):
        now = layer()
        for j in range(i+1):
            for k in range(j+1):
                a = add(prev[j][k], older[j][k], 1)
                b = add(now[j-1][k] if j else (0,)*4,
                        now[j-2][k] if j > 1 else (0,)*4, 2)
                c = add(now[j][k-1] if k else (0,)*4,
                        now[j][k-2] if k > 1 else (0,)*4, 3)
                now[j][k] = (a+b+c+(i == 0), a, b, c)
        yield now[i][i][0]
        prev, older = now, prev


def published(path, expected):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == expected
    row = re.search(r"\[(\d[\d,\s\\]*)\]", raw.decode("ascii"))[1]
    data = [int(re.sub(r"[\s\\]", "", v)) for v in row.split(",")]
    assert len(data) == 200
    return [1] + data


def check(model):
    z, t, u, v, b, p, s, e, q = S.symbols("z t u v b p s e q")
    if model == "G":
        num, den, critical = z**2, 1-z+z**2, S.Rational(1, 2)
        pair_sum = (e+p*t**2*(e-1))/(t*(e-1))
        outer = (-11-S.sqrt(105))/4
        ratio = (q+S.Rational(11, 4))/(6*(q**2-5*q/4+S.Rational(13, 16)))
        lower = S.Rational(2, 21)
    else:
        num, den, critical = z, 1+z-z**2, S.sqrt(2)-1
        pair_sum = (1-e)*(p*t**2-1)/(e*t)
        outer = (-3-S.sqrt(5))/2
        ratio = (q+S.Rational(3, 2))/(3*(-q**2+q+S.Rational(9, 4)))
        lower = S.Rational(1, 6)

    def r(x):
        return num.subs(z, x)/den.subs(z, x)

    # Symmetric polynomials in u and s-u, with product p.
    def pair(x, target):
        a, c = x, target-x
        value = (r(a)+r(c)-e)*den.subs(z, a)*den.subs(z, c)
        return S.rem(S.cancel(value), x**2-target*x+p, x)

    poly = S.Poly(pair(u, s), s)
    # The quadratic uses the scaled variables tu,tv. Undo that change.
    roots = (-poly.nth(1)/poly.nth(2)).subs(p, p*t**2)/t
    assert poly.degree() == 2 and S.cancel(roots-pair_sum) == 0
    assert S.simplify(r(critical)-S.Rational(1, 3)) == 0
    assert S.simplify(pair_sum.subs({e: S.Rational(2, 3), p: 1, t: critical})
                      - 2 - outer - 1/outer) == 0
    assert outer < -1
    for x in (critical, critical*outer, critical/outer):
        assert S.simplify(den.subs(z, x)).is_zero is False

    # If x has modulus 1 and q is its real part, its mate is 2q-x.
    # The scaled pair has sum 2tq and product t squared.
    real_eq = poly.as_expr().subs({s: 2*critical*q, p: critical**2,
                                   e: 2*(S.Rational(1, 3)-(1-q)*ratio)})
    assert S.simplify(real_eq) == 0
    # A negative minimum can occur only at an endpoint or critical point.
    for j, part in enumerate(S.fraction(S.together(ratio-lower))):
        a = S.Poly(part, q)
        assert a.degree() <= 2
        tests = [-1, 1] + [v0 for v0 in S.solve(a.diff().as_expr(), q) if -1 < v0 < 1]
        lo = min(a.eval(x) for x in tests)
        assert lo > 0 if j == 1 else lo >= 0

    def d(x):
        return x/den.subs(z, t*x)

    parts = 0
    for pole in S.solve(den, z):
        parts -= num.subs(z, pole)*z/(pole*den.diff(z).subs(z, pole)*(pole-z))

        def h(x):
            return t*x/(pole-t*x)

        value = (d(u)*(u-b)*h(v)-d(v)*(v-b)*h(u)
                 + d(u)*d(v)*(v-u)*h(b)/d(b))
        assert S.cancel(value, extension=True) == 0
    assert S.cancel(parts-r(z), extension=True) == 0
    print(model, "kernel, sum of roots, energy and both wall identities agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    hashes = ["ed424c38fff05fc7694ae4d849ea7d646b32a63ad4ed0b6232737944220a6ed3",
              "5e0b90887ff2b76d75a3432527a463b9499d9f6719610feb1b37d15f42465bcb"]
    for i, model in enumerate("GH"):
        check(model)
        path = Path(sys.argv[1]) / ("kz-" + model.lower() + "200.txt")
        assert list(tables(model, 200)) == published(path, hashes[i])
        print(model, "matches all 200 published terms")
