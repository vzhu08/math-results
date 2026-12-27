"""Exact finite checks for the two Zeilberger exponents and the deformation.

Run with Python 3.8+ and assertions enabled. The integer expansions and the
finite-field interpolation checks are independent of the product proof.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def coefficient(n, form):
    """Expand one factor at a time, discarding unattainable exponents."""
    powers = tuple(range(n)) if form != "printed" else tuple(reversed(range(n)))
    target = tuple(i + a for i, a in enumerate(powers))
    zero = (0,) * n
    terms = {zero: 1}

    def multiply(factor):
        nonlocal terms
        result = defaultdict(int)
        for old, a in terms.items():
            for shift, b in factor:
                if all(old[i] + k <= target[i] for i, k in shift):
                    new = list(old)
                    for i, k in shift:
                        new[i] += k
                    result[tuple(new)] += a * b
        terms = {e: a for e, a in result.items() if a}

    for i in range(n):
        if form == "polynomial":
            multiply([((), 1), (((i, 1),), 1)])
        else:
            multiply([(((i, k),), comb(powers[i], k)) for k in range(powers[i] + 1)])
            multiply([(((i, k),), 1) for k in range(target[i] + 1)])
        for j in range(i + 1, n):
            multiply([(((j, 1),), 1), (((i, 1),), -1)])
            if form == "polynomial":
                multiply([((), 1), (((j, 1),), 1), (((i, 1), (j, 1)), 1)])
            else:
                cap = min(target[i], target[j])
                multiply([(((i, k), (j, k)), 1) for k in range(cap + 1)])
        # No later factor contains variable i.
        terms = {e: a for e, a in terms.items() if e[i] == target[i]}
    return terms.get(target, 0)


def product_value(n):
    return prod(Fraction(factorial(3*i+1), factorial(n+i)) for i in range(n))


def weights(m):
    exponents = [3*i + r for i in range(m+1) for r in (0, 1)]
    w = {r: Fraction(1, prod(r-s for s in exponents if s != r)) for r in exponents}
    for k in range(2*m+2):
        assert sum(a * r**k for r, a in w.items()) == int(k == 2*m+1)
    expected = Fraction(-3**m * factorial(2*m), factorial(3*m+1) * factorial(m))
    assert sum(a for r, a in w.items() if r % 3 == 0) == expected
    return w


# Use a split prime, keeping all nodes distinct even in the wheel tests.
P, Q = 1000003, 499501
Q2 = Q**2 % P


def selections(n, used=()):
    s = 2 * len(used)
    if s == 2*n:
        yield used
    else:
        for k in range(s+1):
            if k not in used:
                yield from selections(n, used + (k,))


def deformation(z):
    """Use the Lagrange sum after canceling each one-body h denominator."""
    n = len(z) // 2
    assert len(set(z)) == len(z) == 2*n
    h = [[(Q*x - Q2*y) % P for y in z] for x in z]
    total = 0
    for chosen in selections(n):
        cutoff = {k: 2*l for l, k in enumerate(chosen)}
        num = prod(h[i][j] for i, j in combinations(range(2*n), 2)
                   if j < cutoff.get(i, 2*n))
        if not num:
            continue
        den = 1
        for l, k in enumerate(chosen):
            s = 2*l
            if k < s:
                num *= h[s][k]
            den *= prod(z[k] - z[i] for i in range(s+1) if k != i)
        for i, j in combinations(chosen, 2):
            num *= (z[j]-z[i]) * h[i][j]
        total += num * pow(den, -1, P)
    return (-1)**(n*(n-1)//2) * total % P


def checks(n):
    z = list(range(1, 2*n+1))
    base = deformation(z)
    for i, j in combinations(range(2*n), 2):
        a = z.copy()
        a[i], a[j] = a[j], a[i]
        assert deformation(a) == base
        a = z.copy()
        a[j] = z[i] * Q2 % P
        rest = [v for k, v in enumerate(z) if k not in (i, j)]
        fused = prod(Q*z[i] - v for v in rest) * deformation(rest)
        assert deformation(a) == fused % P
    for i, j, k in combinations(range(2*n), 3):
        a = z.copy()
        a[j], a[k] = z[i]*Q2 % P, z[i]*Q % P
        assert deformation(a) == 0
    t = 3**(n*(n-1)//2) * int(product_value(n))
    # Total degree <= 2n(n-1) follows already from the coordinate bounds.
    d = 2*n*(n-1) + 1
    values = [deformation([1 + k*i for i in z]) for k in range(1, d+1)]
    assert sum((-1)**k * comb(d, k+1) * v for k, v in enumerate(values)) % P == t % P
    for x in (7 * n, 13 * n):
        def point(u):
            return deformation([u] + z[1:]) * prod(u-v for v in z[1:])
        assert (point(x) + Q * point(Q*x % P) + Q2 * point(Q2*x % P)) % P == 0


if __name__ == "__main__":
    assert __debug__ and (Q2 + Q + 1) % P == 0 and Q != 1
    for n in range(7):
        b = product_value(n)
        assert coefficient(n, "intended") == coefficient(n, "polynomial") == b
        assert coefficient(n, "printed") == 1
        print("n =", n, " corrected =", b, " printed = 1")
    for m in range(25):
        weights(m)
    for n in range(1, 6):
        checks(n)
    print("Weight checks through m = 24 and deformation checks through n = 5 passed.")
