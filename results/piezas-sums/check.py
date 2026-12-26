"""Exact term checks, plus floating-point diagnostics for the principal logs."""
from cmath import exp, log, pi
from fractions import Fraction
from math import fsum


def terms(k, r, limit):
    # Cancel (1)_n/n! in the generalized hypergeometric coefficient.
    z = Fraction((k - 1)**(k - 1), k**k)
    term = Fraction(1)
    for n in range(limit):
        yield term
        term *= z
        for j in range(k - 1):
            term *= (n + Fraction(r + j, k - 1)) / (n + Fraction(k + 1 + j, k))


def moment(p, n):
    """Integrate t^p (1-t)^n by expanding the second factor."""
    value = 0
    signed = 1
    for j in range(n + 1):
        value += Fraction(signed, p + j + 1)
        signed = -signed * (n - j) // (j + 1)
    return value


def exact(limit):
    total = 0
    for k in range(3, 35):
        for n, (a, b) in enumerate(zip(terms(k, k-2, limit), terms(k, k-1, limit))):
            p = (k-1) * n + k-3
            first = (k-1) * moment(p, n) - k * moment(p+1, n)
            second = moment(p+2, n)
            assert a == (k-1)*(k-2) * first
            assert b == k * second
            total += 2
    print(total, "exact checks by expanded polynomial integration")


def roots(k):
    # Simultaneous Aberth corrections. Used only for diagnostics.
    z = [1.5 * exp(2j*pi*(j+0.37)/k) for j in range(k)]
    for _ in range(100):
        steps = []
        for i, x in enumerate(z):
            p = x**k - x + 1
            deriv = k*x**(k-1) - 1
            repulsion = sum(1/(x-y) for j, y in enumerate(z) if i != j)
            steps.append(p/(deriv-p*repulsion))
        z = [x-d for x, d in zip(z, steps)]
        if max(map(abs, steps)) < 1e-14:
            break
    assert max(abs(x**k-x+1) for x in z) < 1e-12
    assert min(abs(x-y) for i, x in enumerate(z) for y in z[:i]) > 1e-4
    return z


def numerical(k):
    r = roots(k)
    logs = (-sum(x*log(1-x) for x in r),
            -sum(log(1-x)/((k-1)*x-k) for x in r))
    series = (float(sum(terms(k, k-2, 28))/((k-1)*(k-2))),
              float(sum(terms(k, k-1, 28))/k))
    h = 4096
    values = [[], []]
    for i in range(h+1):
        t = i/h
        w = (1 if i in (0, h) else 4 if i % 2 else 2) / (3*h)
        den = 1 - (1-t) * t**(k-1)
        values[0].append(w * t**(k-3) * (k-1-k*t) / den)
        values[1].append(w * t**(k-1) / den)
    err = max(max(abs(v-z), abs(v-fsum(f))) for v, z, f in zip(series, logs, values))
    assert err < 1e-10
    return err


if __name__ == "__main__":
    exact(20)
    print("k=3..24, largest numerical discrepancy %.3g" %
          max(numerical(k) for k in range(3, 25)))
