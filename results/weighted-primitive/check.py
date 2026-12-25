"""Exact arithmetic for the interval and stability certificates in paper.tex."""

from fractions import Fraction as F
from math import factorial


def scaled(c, m):
    """Return 10^17 H_m(c) using the integer sum from Lemma 2."""
    p, q = c.numerator, c.denominator
    fm = factorial(m)
    total = sum((k + 2) * (-q) ** k * p ** (m - k) * (fm // factorial(k)) ** 2
                for k in range(m + 1))
    return F(10**17 * total, 2 * fm**2 * p**m)


def check():
    endpoints = [
        ("1.0986702957852257", -3),
        ("1.0986702957852258", 4),
        ("0.1888843198743729", 44),
        ("0.1888843198743730", -29),
    ]
    for decimal, floor in endpoints:
        c = F(decimal)
        # The positive ratios decrease in k for k >= 2.
        if not 5 < c * 4 * 9:
            raise ArithmeticError("Alternating tail estimate failed")
        if not floor < scaled(c, 19) < scaled(c, 18) < floor + 1:
            raise ArithmeticError(decimal)
        print(f"{decimal}: {floor} < 10^17 H(c) < {floor+1}")
    # Integral of s^3(1-4 log s)^2 from 0 to 1.
    mass = sum(F(a * factorial(i), 4 ** (i + 1))
               for i, a in enumerate((1, 8, 16)))
    bound = mass - F("1.098")**2 - F("0.18")**2
    if mass != F(5, 4) or not bound == F("0.011996") < F("0.18")**2:
        raise ArithmeticError("Kernel estimate failed")
    print(f"Squared residual norm < {bound} < (0.18)^2")


if __name__ == "__main__":
    check()
