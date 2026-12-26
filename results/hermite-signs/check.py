"""Exact rational examples for the first simultaneous Gaussian quadrature rule."""
from fractions import Fraction as F

# Represent all interval ends as integers divided by Q. The nodes and means
# use a common rescaling so every polynomial coefficient is an integer.
BITS = 152
Q = 1 << BITS


def value_interval(p, left, right):
    """Bounds on Q**degree * p([left/Q, right/Q]) by interval Horner."""
    low = high = p[-1]
    for j, c in enumerate(reversed(p[:-1]), 1):
        u = c << (BITS*j)
        if left == right:
            low = high = left*low + u
        else:
            ends = (low*left, low*right, high*left, high*right)
            low, high = min(ends) + u, max(ends) + u
    return low, high


def isolate(p, cuts):
    """One simple root in each open interval by signs and total degree."""
    assert len(cuts) == len(p)
    roots = []
    for left, right in zip(cuts, cuts[1:]):
        a = value_interval(p, left, left)[0]
        b = value_interval(p, right, right)[0]
        assert left < right and a*b < 0
        while right-left > 1:
            mid = (left+right)//2
            c = value_interval(p, mid, mid)[0]
            if not c:
                left = right = mid
            elif (c > 0) == (a > 0):
                left = mid
            else:
                right = mid
        roots.append((left, right))
    return roots


def moments(center, var, deg):
    values = [1, center]
    for k in range(2, deg+1):
        values.append(center*values[-1] + (k-1)*var*values[-2])
    return values


def check(m, v, b, scale=1):
    """Centers 0 (m times) and v, common standard deviation scale."""
    assert 0 < b < min(v)
    var = scale**2
    gap = var * (F(m, b*b) + sum(F(1, (z-b)**2) for z in v))
    assert gap <= 1
    centers = [0]*m + v
    n = len(centers)
    end = Q*(max(v)+10*scale*n)
    p, roots = [1], []
    for z in centers:
        # Apply (x-z) - var * d/dx.
        t = [0] + p
        for i, c in enumerate(p):
            t[i] -= z*c
            if i:
                t[i-1] -= var*i*c
        p = t
        cuts = [-end] + [(a+b1)//2 for a, b1 in roots] + [end]
        roots = isolate(p, cuts)

    # Certify all moment conditions on the monic product.
    for z in set(centers):
        d = centers.count(z)
        moments_z = moments(z, var, n+d-1)
        for j in range(d):
            assert sum(c*moments_z[i+j] for i, c in enumerate(p)) == 0

    # As a polynomial in r, E[(p(X)-p(r))/(X-r)] for X centered at 0.
    mu = moments(0, var, n-1)
    num = [sum(p[k]*mu[k-1-j] for k in range(j+1, n+1)) for j in range(n)]
    for i, (left, right) in enumerate(roots):
        lo, hi = value_interval(num, left, right)
        weight_sign = 1 if i < m else (-1)**(i-m)
        derivative_sign = (-1)**(n-i-1)
        assert (lo > 0 if weight_sign == derivative_sign else hi < 0)
    return n, int(gap == 1)


def run():
    # Both sides have degree at most nine, so ten values suffice.
    for q in range(2, 12):
        a = 2*(1+3*q*q)
        d = q*(1-q)**2
        left = 2*a**3 - 27*a*a*d - 108*a*d*d - 108*d**3
        right = 4*(4-3*q+6*q*q-3*q**3)*(3*q**3+3*q*q+3*q-1)**2
        assert left == right
    cases = []
    for n in range(1, 9):
        # Shift the leftmost center to zero. c is just above 4.10939.
        scale = 10**6
        low, a = 0, 10*scale
        while a-low > 1:
            mid = (a+low)//2
            if 2*mid*mid <= 4109390**2*n:
                low = mid
            else:
                a = mid
        assert 4109390**2*n < 2*a*a < 4109400**2*n
        cases.append(check(n, [a]*n + [2*a]*n, F(496933*a, 10**6), scale))
    for m, v, b in [(1, [4]*3, 2), (2, [4]*2, 2), (3, [4], 2),
                    (5, [6]*4, 3), (1, [6]*8, 2), (2, [5, 6, 9, 9], 2),
                    (4, [7, 8, 9, 11, 12], 3), (3, [6, 6, 8, 9, 15], 3)]:
        cases.append(check(m, v, b))
    print("Critical polynomial identity checked")
    print(len(cases), "rules,", sum(x[0] for x in cases), "weight signs,",
          sum(x[1] for x in cases), "cases of equality in the separation test")


if __name__ == "__main__":
    run()
