"""Exact finite examples for CATALOGUE.md and BINARY.md. Python 3.7+."""

from fractions import Fraction
from itertools import product
from math import gcd


def coeff(poly, i):
    return poly[i] if 0 <= i < len(poly) else 0


def quotient(p, q, n):
    assert q[0] == 1
    a = []
    for i in range(n):
        a.append(coeff(p, i) - sum(q[j] * a[i-j] for j in range(1, min(len(q), i+1))))
    return a


def prefix_interval(p, q, digits):
    """Intersect (2), allowing early negative or zero terms."""
    assert 1 <= digits[0] <= p[0]
    assert max(map(abs, digits)) <= max(map(abs, p)) + sum(map(abs, q))
    n = len(digits)
    lo, hi = Fraction(1), Fraction(p[0] + 1)
    for u, a in zip(quotient(p, q, n), quotient(digits, q, n)):
        if not a:
            if u not in (-1, 0):
                return None
        else:
            left, right = sorted((Fraction(u, a), Fraction(u + 1, a)))
            lo, hi = max(lo, left), min(hi, right)
            if lo > hi:
                return None
    return lo, hi


def passes(p, q, x_bits, m):
    """One specification at one depth. x_bits = floor(2^m / |r|)."""
    modulus = 1 << m
    assert 0 <= x_bits < modulus and q[0] == 1
    tol = 1 << ((m + 1) // 2)
    height = 1 + max(map(abs, p)) + sum(map(abs, q))
    bound = height ** 2
    registers = [0] * (len(q) - 1)
    i = 0
    while bound <= modulus:
        v = (-coeff(p, i) * x_bits - sum(a*b for a, b in zip(q[1:], registers))) % modulus
        if x_bits + tol + 1 < v < modulus - tol:
            return False
        registers = [v] + registers[:-1]
        i += 1
        bound *= height ** 2
    return True


def check():
    # Endpoint from review. Every error is one. An actual witness uses 2*n.
    for n in range(1, 41):
        assert prefix_interval([1], [1, -3], [1] + [-1]*(n-1)) == (
            Fraction(2 * 3**(n-1), 3**(n-1)+1), Fraction(2))
    # At t=phi, N_i=Lucas(i+4)+1, u_i=Lucas(i+5)+1.
    p, q, d = [12, -5, -8], [1, -2, 0, 1], [8, -4, -5]
    a, b = 1, 1
    for i in range(600):
        a, b = b, a+b
    lower, upper = sorted((Fraction(b, a), Fraction(a+b, b)))
    for n in (3, 5, 10, 30, 100, 250):
        left, right = prefix_interval(p, q, d + [0]*(n-3))
        assert left < lower < upper < right
    for m in range(1, 513):
        bits = (1 << m) // upper
        assert bits == (1 << m) // lower
        assert passes(p, q, bits, m)
    assert not passes(p, q, (1 << 192) // 4, 192)
    # Dyadic tests on rational paths and eventual rejection for incompatible powers.
    trials = 0
    for num, den, base in product(range(2, 15), range(1, 14), range(2, 6)):
        if den >= num or gcd(num, den) != 1:
            continue
        for m in (1, 5, 16, 64, 128):
            assert passes([num], [1, -base], (den << m) // num, m)
            trials += 1
        assert not passes([1], [1, -base], (1 << 128) // 3, 128)
    # Extreme cylinder tails in the dimension argument, including all top digits.
    for base in range(3, 32):
        for k in range(2, base):
            for tail in (Fraction(base-k, base-1), Fraction(1)):
                assert (-tail) % 1 == 1 - tail <= Fraction(k, base)
    print("40 endpoint prefixes, 6 Lucas prefixes, 512 golden-ratio stages,",
          trials, "rational stages, rejection and tail checks passed.")


if __name__ == "__main__":
    check()
