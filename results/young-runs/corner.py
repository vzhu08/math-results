"""Two exact corner tests. Python 3.12 and SymPy 1.14, no data files."""
from itertools import permutations
from math import isqrt

from sympy import QQ, Rational, sqrt


class Jet:
    """F[s]/s^4 over the number field selected by run()."""

    def __init__(self, *coeffs):
        self.v = tuple(K.convert(c) for c in coeffs) + (K.zero,)*(4-len(coeffs))

    def __getitem__(self, n):
        return self.v[n]

    def __add__(self, other):
        if not isinstance(other, Jet):
            other = Jet(other)
        return Jet(*(x+y for x, y in zip(self.v, other.v)))

    __radd__ = __add__

    def __neg__(self):
        return Jet(*(-x for x in self.v))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet(*(x*other for x in self.v))
        return Jet(*(sum(self[i]*other[n-i] for i in range(n+1)) for n in range(4)))

    __rmul__ = __mul__

    def inv(self):
        c = K.one / self[0]
        v = [c]
        for n in range(1, 4):
            v.append(-c*sum(self[i]*v[n-i] for i in range(1, n+1)))
        return Jet(*v)

    def __truediv__(self, other):
        return self * (other if isinstance(other, Jet) else Jet(other)).inv()

    def __rtruediv__(self, other):
        return self.inv()*other


def terms(H, u, v):
    # u,v = sqrt(2),sqrt(5) for H, sqrt(105),sqrt(-3) for G.
    t = Jet(u-1 if H else K.one/2)
    b0 = (-3-v)/2 if H else (-11-u)/4
    d = 1 if H else -1

    def D(z):
        return 1+d*z*(1-z)

    def N(z):
        return z if H else z*z

    def R(z):
        return N(z)/D(z)

    def f(x):
        return x/D(t*x)

    def pair(x, y):
        p, e = x*y, R(t*x)+R(t*y)
        other = ((1-e)*(p*t*t-1)/(e*t) if H else
                 (e+p*t*t*(e-1))/(t*(e-1)))
        w = other-x-y
        # Newton lifting of the exterior root of b^2 - wb + p.
        b = Jet(b0)
        for _ in range(2):
            b -= (b*b-w*b+p)/(2*b-w)
        assert not any((b*b-w*b+p).v)
        return p/b, b

    def F(x, y):
        return f(x)*(x-pair(x, y)[1])

    def C(x, y):
        return f(x)*f(y)*(y-x)/f(pair(x, y)[1])

    poles = []
    for sign in (-1, 1):
        rho = Jet((1+sign*v)/2)
        assert not any(D(rho).v)
        c = -N(rho)/(rho*d*(1-2*rho))
        poles.append((rho, c))

    s, one = Jet(0, 1), Jet(1)
    norm = F(one, one)
    norm = norm*norm*norm
    tri = [1+s, one, 1/(1+s)]
    field, error = [], []
    for i, j, k in permutations(range(3)):
        sign = (1 if j == (i+1) % 3 else -1)/norm
        x, y, z = tri[i], tri[j], tri[k]
        field.append((sign*F(x, y)*F(x, z)*F(y, z), x, 1/z))
        if i < j:
            a, _ = pair(x, y)
            w = sign*C(x, y)*F(x, z)*F(y, z)
            field.append((w, a, 1/z))
            for rho, c in poles:
                error.append((w*c*t*z/(rho-t*z), a, t/rho))
        if j < k:
            a, b = pair(y, z)
            w = sign*C(y, z)*F(x, y)*F(x, z)
            field.append((w, x, 1/b))
            for rho, c in poles:
                error.append((w*c*t*a/(rho-t*a), t/(rho*b), 1/b))
    if not H:
        # Subtract w=(delta_00+delta_01)/2 from the field, Lw from the error.
        field.append((-s*s*(1+s)/2, Jet(0), s))
        for rho, c in poles:
            a = t/rho
            error.append((s*s*s*c*(1+1/a)/2, Jet(0), a))
            error.append((-s*s*s*c/(2*a), Jet(0), Jet(0)))
    return field, error


def paired(left, right):
    # Sum over i,j >= 0 by geometric series. Two independent jet variables.
    result = K.zero
    for c, x, y in left:
        # [s^3] c (x-x0)^k (y-y0)^l
        local = []
        v = c
        for k in range(4):
            z = v
            for l in range(4-k):
                if z[3]:
                    local.append((k, l, z[3]))
                z = z*(y-y[0])
            v = v*(x-x[0])
        for d, a, b in right:
            p, q = (1-a*x[0]).inv(), (1-b*y[0]).inv()
            ux, uy = a*p, b*q
            xp, yp = [d*p*q], [Jet(1)]
            for _ in range(3):
                xp.append(xp[-1]*ux)
                yp.append(yp[-1]*uy)
            for k, l, h in local:
                result += h*sum(xp[k][i]*yp[l][3-i] for i in range(4))
    return result


def enclosure(expr):
    # After conjugate poles cancel, only real square roots remain.
    low = high = 0
    scale = 10**12
    for root, coeff in expr.as_coefficients_dict().items():
        assert root in [1, sqrt(2), sqrt(5), sqrt(10), sqrt(105)]
        assert coeff.is_Rational
        n = isqrt(int(root**2)*scale**2)
        lo, hi = Rational(n, scale), Rational(n+1, scale)
        low += min(coeff*lo, coeff*hi)
        high += max(coeff*lo, coeff*hi)
    return low, high


def run(H):
    global K
    a, b = (sqrt(2), sqrt(5)) if H else (sqrt(105), sqrt(-3))
    K = QQ.algebraic_field(a, b)
    field, error = terms(H, K.from_sympy(a), K.from_sympy(b))
    summed = [(c/(1-x), x, y) for c, x, y in error]
    print('H' if H else 'G')
    limits = [(2900, 3000), (146, 147), (9, 10)] if H else [
        (7700, 7800), (9100, 9200), (147, 148)]
    data = [sum(c[3] for c, _, _ in field),
            paired([(c, y, x) for c, x, y in field], error),
            paired(summed, summed)]
    for label, value, (l, h) in zip(('origin', 'pairing', 'norm squared'), data, limits):
        exact = K.to_sympy(value).expand()
        low, high = enclosure(exact)
        assert l < low*1000 <= high*1000 < h
        print(label, exact, f'in ({l}/1000, {h}/1000)', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run(False)
    run(True)
