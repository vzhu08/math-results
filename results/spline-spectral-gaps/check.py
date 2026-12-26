"""Exact separators for small uniform spline spaces. Standard library only."""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import factorial, gcd


def determinant(a):
    """Fraction-free elimination with row exchanges on an integer matrix."""
    last = sign = 1
    n = len(a)
    for i in range(n-1):
        if not a[i][i]:
            j = next((j for j in range(i+1, n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        for j in range(i+1, n):
            for k in range(i+1, n):
                z = a[j][k]*a[i][i] - a[j][i]*a[i][k]
                assert z % last == 0
                a[j][k] = z//last
        last = a[i][i]
    return sign*a[-1][-1]


def pencil(p, k, u, lam):
    # x on [-1,1]. Even monomials and i times the odd monomials.
    # Only the top left block is rescaled, by a common positive factor.
    r = range(p+1)
    scale = 1
    for j in range(1, 2*p+2, 2):
        scale = scale*j//gcd(scale, j)
    traces = [[0 if n < j else factorial(n)//factorial(n-j) *
               ((-u, 1), (1, u))[j % 2][n % 2] for n in r]
              for j in range(k+1)]
    a = [[0 if (i+j) % 2 else
          4*i*j*scale//(i+j-1) - lam*scale//(i+j+1) for j in r]
         + [row[i] for row in traces] for i in r]
    return determinant(a + [row+[0]*(k+1) for row in traces])


def interpolate(xs, ys):
    out = [0]*len(xs)
    for x, y in zip(xs, ys):
        basis, z = [1], 1
        for t in xs:
            if x != t:
                basis = [v-t*w for v, w in zip([0]+basis, basis+[0])]
                z *= x-t
        out = [v + Fraction(y*w, z) for v, w in zip(out, basis)]
    return out


def value(a, x):
    y = a[-1]
    for z in a[-2::-1]:
        y = x*y + z
    return y


def probes(a):
    """Decimal proposals only. All signs below are certified over Q."""
    if len(a) == 2:
        return [-a[0]/a[1]]
    deriv = [j*c for j, c in enumerate(a) if j]
    points = [D(-1)] + probes(deriv) + [D(10**7)]
    roots = []
    for l, r in zip(points, points[1:]):
        sign = value(a, l)
        for _ in range(123):
            x = (l+r)/2
            if value(a, x)*sign > 0:
                l = x
            else:
                r = x
        roots.append((l+r)/2)
    return roots


def check(p, k):
    d = p-k
    grid = range(k+2)
    samples = [interpolate([u*u for u in grid],
                           [pencil(p, k, u, lam) for u in grid])
               for lam in range(d+1)]
    rows = [interpolate(range(d+1), ys) for ys in zip(*samples)]
    ends = [probes([D(c.numerator)/D(c.denominator) for c in row])
            for row in (rows[0], rows[-1])]
    cuts = [Fraction((max(a[j] for a in ends) +
                      min(a[j+1] for a in ends))/2) for j in range(d-1)]
    assert all(x < y for x, y in zip([0]+cuts, cuts))
    # Each polynomial has a root between successive cuts, including
    # the two outer intervals. Every nonnegative mixture does too.
    for row in rows:
        assert row[-1]*rows[0][-1] > 0
        for j, x in enumerate(cuts, 1):
            assert (-1)**(d-j)*row[-1]*value(row, x) > 0
    return d-1


if __name__ == "__main__":
    getcontext().prec = 65
    # Clear 1+u^2 in the quadratic example. Verify the full polynomial
    # up to a constant at a grid determining both degrees.
    scales = set()
    for u in (0, 1):
        for x in (1, 2, 3):
            f = (2+4*u*u)*x*x - (120+88*u*u)*x + 480*u*u
            scales.add(Fraction(pencil(2, 0, u, x), f))
    assert len(scales) == 1 and 0 not in scales
    print("Quadratic pencil identity checked")
    groups = [check(p, k) for p in range(2, 11) for k in range(p-1)]
    print(len(groups), "degree-continuity pairs,", sum(groups),
          "strict gaps checked for all phases")
