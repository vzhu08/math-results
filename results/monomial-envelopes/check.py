"""Finite exact cross-checks for the monomial envelope paper. Python 3.7+."""

from fractions import Fraction as Q
from math import factorial


def choose(n, k):
    return 0 if k > n else factorial(n) // (factorial(k) * factorial(n-k))


def coefficients(limit):
    count = 0
    for n in range(2, limit + 1):
        for i in range(n + 1):
            for k in range(n + 1):
                # Compare integer numerators after multiplication by (2n)^k * 2.
                c = choose(n, k)
                gap = (c + int(k == 0) + 2 * choose(i, k)) * (2*n)**k
                gap -= 2 * c * (n**k + (2*i)**k)
                assert gap >= 0 and (k < 3 or gap > 0), (n, i, k)
                count += 1
    return count


def planes(limit):
    count = 0
    for n in range(2, limit + 1):
        for r in (Q(101, 100), Q(6, 5), Q(3, 2), Q(2), Q(3), Q(5), Q(10)):
            # Meet the two affine pieces on the diagonal in the original box.
            x = (n-1) * (r**n - 1) / (n * (r**(n-1) - 1))
            t = (x-1) / (r-1)
            assert 0 < t < 1
            lower = n*x - (n-1)
            assert lower == r**(n-1) * (n*x - (n-1)*r)
            upper = 1 + t * (r**n - 1)
            margin = upper + lower - 2*x**n
            assert (margin == 0 if n == 2 else margin > 0), (n, r)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    print(coefficients(70), "coefficients and", planes(100), "plane comparisons passed.")
