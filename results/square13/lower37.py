"""Exact exclusions at 36 nodes. Run next to lower.py with SymPy 1.14."""
import sympy as sp
from lower import (a, b, d, h, k, B, K, M, C, A, D, e, s, m, T, moment,
                   inverse, V, conic)


def three_generic(c):
    x, y, z = sp.symbols("x y z")

    def row(t, ratio):
        return B.subs({a: t, b: ratio*t*t})

    other = sp.Rational(1, 4)-c
    X, Y, Z = row(x, c), row(y, other), row(z, other)
    weight = b if c else d
    wt = weight.subs({a: x, b: c*x*x})
    single = X[:4, :]
    mass = (X.T*K*X - wt*single.T*inverse(V, weight)*single)[0].expand()
    pair = (X.T*K*Y)[0].expand()
    same = (Y.T*K*Z)[0].expand()
    front = sp.resultant(pair.subs(y, z), same, z)
    last = sp.resultant(pair, front, y)
    assert sp.degree(last, x) == 54
    assert sp.degree(mass, x) == (6 if c else 3)
    assert sp.gcd(sp.Poly(last,x), sp.Poly(mass,x)).degree() == 0
    print("Singleton b/a^2 =", c, "resultant and mass condition coprime")


def residual(z0, z1, weight):
    # N times the remaining moments. Generic denominator z0+z1*t.
    N = z0**2+s*z0*z1-m*z1**2
    p, q = z0+s*z1, -z1
    values = []
    for i in range(4):
        values.append(sp.expand(N*moment(weight*a**i)-M*p))
        p, q = sp.expand(A*p+m*q), sp.expand(p+(A+s)*q)
    return values


def signs():
    axis = residual(C, k, d)
    diag = residual(D, e, b)
    u, v, w = [axis[i]-axis[i+1] for i in range(3)]
    return [T[0, 0], u*w-v**2, diag[1]*diag[3]-diag[2]**2]


def two_generic(weight, intervals):
    G = sp.groebner([conic(weight), T.det().expand()], k, h,
                    order="lex", domain=sp.QQ)
    assert [p.LM().exponents for p in G.polys] == [(1,0), (0,8)]
    p = sp.Poly(G.polys[1].as_expr(), h)
    assert p.gcd(p.diff()).degree() == 0
    assert p.count_roots(-sp.oo, sp.oo) == len(intervals)
    tests = [sp.Poly(G.reduce(q.expand())[1], h) for q in signs()]
    for left, j in intervals:
        lo, hi = sp.Rational(left, 10**12), sp.Rational(left+1, 10**12)
        assert p.eval(lo)*p.eval(hi) < 0
        assert tests[j].count_roots(lo, hi) == 0 and tests[j].eval(lo) < 0
        print(left, "excluded by test", j)


three_generic(sp.S.Zero)
three_generic(sp.Rational(1, 4))
two_generic(b, [(1873587514286,0), (1878169121126,0), (2063544992120,0),
                (2107901855338,0), (2213892076102,0), (2459187431030,0)])
two_generic(d, [(1239387846774,0), (1782067143619,0),
                (2323076272341,1), (2571182598996,2)])
