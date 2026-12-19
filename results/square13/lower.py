"""Two rational quotient certificates for the degree-13 lower bound (SymPy 1.14)."""
import sympy as sp

a, b, u, v, x, y, h, k = sp.symbols("a b u v x y h k")
d = a**2 - 4*b
B = sp.Matrix([1, a, a**2, b, a**3, a*b])
V = B[:4, :]


def moment(poly):
    terms = sp.Poly(poly.subs({a: u+v, b: u*v}), u, v).terms()
    return sum(c/((2*i+1)*(2*j+1)) for (i, j), c in terms)


def inverse(F, weight):
    return (weight*F*F.T).applyfunc(moment).inv()


def certify(f, g, r, x, y, nx, ny, expected):
    # Basis ordered by the exponent of y first, then that of x.
    basis = [x**i*y**j for j in range(ny) for i in range(nx)]
    ideal = sp.groebner([f, g], y, x, order="lex", domain=sp.QQ)
    assert {p.LM().exponents for p in ideal.polys} == {(0, nx), (ny, 0)}

    def column(w):
        rem = sp.Poly(ideal.reduce(sp.expand(w*r))[1], x, y)
        assert all(i < nx and j < ny for i, j in rem.monoms())
        return sp.Matrix([rem.coeff_monomial(t) for t in basis])

    T = sp.Matrix.hstack(*(column(w) for w in basis))
    assert all(c.q % 17 for c in T)
    assert int(T.det().p) * pow(int(T.det().q), -1, 17) % 17 == expected
    # Verify a polynomial identity independently of the reduction algorithm.
    f, g, r = [sp.Poly(p, x, y, domain=sp.QQ).primitive()[1].as_expr()
               for p in (f, g, r)]
    if sp.Poly(f, x, y).LC() > 0:
        f = -f
    if sp.Poly(g, y, x).LC() > 0:
        g = -g
    z = sum(w*c for w, c in zip(basis, T.inv()[:, 0]))
    # T used the original r, so recover its scalar from the constant remainder.
    c = ideal.reduce(sp.expand(z*r))[1]
    assert c.is_Rational and c != 0
    z = sp.expand(z/c)
    qg, rem = sp.div(sp.expand(z*r-1), g, y, x, domain=sp.QQ)
    qf, rem = sp.div(rem, f, y, x, domain=sp.QQ)
    assert rem == 0 and sp.expand(z*r-qf*f-qg*g) == 1
    print("Dimension", len(basis), "determinant mod 17", expected)
    print("Primitive equations:", f, g, r)


K = inverse(B, 1)
axis = B.subs({a: x, b: 0})
diagonal = B.subs({a: y, b: y**2/4})
certify((K*axis)[0], (K*diagonal)[0], (axis.T*K*diagonal)[0], x, y, 3, 3, 6)

M = moment(b*d)
U = (b*d*V).applyfunc(moment)/M
A, L, C = U[1:]
W = sp.Matrix([0, 1, h, k])
s, m = h-2*A, L-A**2
assert m == sp.Rational(400, 6237)


def conic(weight):
    H = inverse(V, weight)
    return sp.expand((U.T*H*U - m*W.T*H*W + s*U.T*H*W)[0])


P = U.col_join(sp.Matrix([A*L+h*m, A*C+k*m]))
Z = W.col_join(sp.Matrix([A*h+L+h*s, A*k+C+k*s]))
D, e = L-4*C, h-4*k
c0, c1 = C*D+k*e*m, C*e+D*k+k*e*s
X = P.row_join(Z)
T = sp.Matrix([[c0, c1], [c1, (c0+s*c1)/m]])/M - X.T*K*X
certify(conic(b), conic(d), sp.expand(T.det()), k, h, 2, 2, 16)
