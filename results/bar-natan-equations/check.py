"""Exact bivariate checks for the two equations in FiftyDollarsBounty.pdf, p. 2.

Run with Python 3.8 or newer. All computations are in Q[x,y]/(x,y)^15.
The paper proves the all-orders statements.
"""

from fractions import Fraction as Q
from math import factorial

N = 14


class Jet(dict):
    def __missing__(self, key):
        return Q(0)

    def __add__(self, other):
        r = Jet(self)
        for key, val in jet(other).items():
            r[key] += val
            if not r[key]:
                del r[key]
        return r

    __radd__ = __add__

    def __neg__(self):
        return Jet((k, -v) for k, v in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        r = Jet()
        other = jet(other)
        for (i, j), a in self.items():
            for (k, l), b in other.items():
                if i + j + k + l <= N:
                    r[i + k, j + l] += a * b
        return Jet((k, v) for k, v in r.items() if v)

    __rmul__ = __mul__

    def through(self, n):
        return Jet((k, v) for k, v in self.items() if sum(k) <= n)

    def swap(self):
        return Jet(((j, i), a) for (i, j), a in self.items())

    def over_sum(self):
        """Divide exactly by x+y, losing one degree of precision."""
        assert not self[0, 0]
        r = Jet()
        for d in range(1, N + 1):
            c = Q(0)
            for j in range(d):
                c = self[d - j, j] - c
                if c:
                    r[d - 1 - j, j] = c
            assert self[0, d] == c
        assert r * s == self
        return r


def jet(a):
    if isinstance(a, Jet):
        return a
    return Jet({(0, 0): Q(a)}) if a else Jet()


def compose(coeff, z):
    assert not z[0, 0]
    r = Jet()
    for k in range(N, -1, -1):
        r = r * z + coeff[k]
    return r


x, y = Jet({(1, 0): Q(1)}), Jet({(0, 1): Q(1)})
s, t = x + y, (x - y) * Q(1, 2)
e = [Q(1, factorial(k + 1)) for k in range(N + 1)]
d = [Q(1)]
for n in range(1, N + 1):
    d.append(-sum((-1)**j * e[j] * d[n - j] for j in range(1, n + 1)))


def E(z):
    return compose(e, z)


def D(z):
    return compose(d, z)


def exp(z):
    return 1 + z * E(z)


def log_unit(z):
    return compose([0] + [Q((-1)**(k + 1), k) for k in range(1, N + 1)], z - 1)


diff = E(s) - E(x)
assert all(j > 0 for i, j in diff)
F = Jet(((i, j - 1), a) for (i, j), a in diff.items()) * D(-s)
G = F.swap()
assert 1 - y * F == E(x) * D(-s)
assert 1 + x * F == exp(x) * E(y) * D(-s)


def recover(u):
    q = (F * D(u)).through(N - 1)
    f = (u - y * q).over_sum()
    h = f + q
    assert x * f + y * h == u
    return f, h


def original(f, h):
    """Substitute in the unscaled source, then cross-multiply literally."""
    g12, g21 = h.swap(), f.swap()
    u, w = x * f + y * h, x * g12 + y * g21
    assert u.through(1) and w.through(1)
    a = exp(-s - u) * ((-y + exp(u) * s) * f + y * h)
    b = exp(-s) * (exp(x) - 1)
    c = exp(-x - u) * (x * y * (f - h) + exp(u) * y * s * h
                       + exp(s * Q(1, 2)) * x * u)
    r = exp(-w) * x * g12 + y * g21
    assert a * (exp(s) - 1) * x == s * u * b
    assert c * w == s * u * r


def check_table(f, h):
    # Numerical coefficients on p. 2, ordered by descending x-power.
    # The second table reverses each positive-degree row.
    rows = {
        0: (4, [-1]),
        1: (96, [3, 5]),
        3: (138240, [-57, -169, -187, -99]),
        5: (69672960, [555, 2558, 5000, 5078, 2669, 780]),
        7: (200658124800, [-31989, -205357, -592097, -964985, -949967,
                          -565943, -186139, -34275]),
        9: (1589212348416000, [5104911, 42750073, 165124408, 376113312,
                               552802446, 542218746, 352835712, 146191048,
                               33851563, 4104741]),
    }
    p = Jet(((n - j, j), Q(a, den)) for n, (den, row) in rows.items()
            for j, a in enumerate(row))
    assert f.through(10) == p
    assert h.through(10) == Q(1, 2) + p.swap()


def main():
    # Multiplication by -2 cancels the degree-n error since 2 D'(0) = 1.
    u = Jet()
    for n in range(1, N):
        err = (F * D(u) + G * D(u + t) - 1).through(n)
        assert not err.through(n - 1)
        u -= 2 * err
    assert not (F * D(u) + G * D(u + t) - 1).through(N - 1)
    assert u.swap() == u + t
    base = -log_unit(E(t))
    k = (u - base.through(N - 1)).over_sum()
    assert k == k.swap() and k.through(1) == s * Q(1, 24)
    f, h = recover(base + s * k)
    assert h == f.swap() + Q(1, 2)
    assert all((i + j) % 2 for i, j in f if i + j)
    check_table(f, h)
    original(f, h)

    # Two distinct elementary continuations agree on all 132 coefficients.
    delta = jet(1)
    for _ in range(11):
        delta *= s
    a, b = recover(base + s * k.through(10))
    c, r = recover(base + s * (k.through(10) + delta))
    for pair in [(a, b), (c, r)]:
        check_table(*pair)
        original(*pair)
    assert (c - a).through(11) == (r - b).through(11) == delta

    # The unrestricted solutions already differ at degree one.
    a, b = recover(base)
    c, r = recover(base + s * s)
    original(a, b)
    original(c, r)
    assert (c - a).through(1) == (r - b).through(1) == s
    assert sum(v for (i, j), v in (b - a).items() if i + j == 2) == -Q(1, 24)
    print("132 coefficients match. Both equations pass on five branches.")
    print("Degree-1 and degree-11 separations and the symmetry obstruction pass.")


if __name__ == "__main__":
    main()
