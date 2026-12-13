"""Rigorous outward bounds for the odd-integer obstruction in (1)."""
from fractions import Fraction as F
from math import isqrt


def roots(n, scale=10**70):
    k = isqrt(n * scale**2)
    return F(k, scale), F(k + 1, scale)


def bounds(m, r):
    assert m > r and (m % 2, r) in [(1, 3), (0, 5)]
    d, N = m + 1, m * (m + 1) + 1 + r
    s = 0 if r == 3 else 1
    a, b = roots(m - r)
    c, e = roots(m)
    _, L = roots(m + r)
    B = N * (L + s + 2) / (d + L)  # increasing in L
    hi = d / a - s * N / (2 * m * e)
    lo = (d / b - (s * N + 2 * B) / (2 * m * c)
          - 3 * N * r**2 / (8 * m * c * (m - r)))
    return lo, hi


def excludes(m, r):
    lo, hi = bounds(m, r)
    assert lo <= hi
    # greatest odd integer <= hi
    return 2 * ((hi - 1) // 2) + 1 < lo


def theorem(q):
    j = isqrt(q) // 2
    return q >= 512 and (4 * j + 1)**2 <= 4 * q < 4 * (2 * j + 1)**2


if __name__ == "__main__":
    passed = []
    for k in range(3, 101):
        q = 2**k
        if excludes(q - 1, 3):
            passed.append(k)
        elif theorem(q):
            raise ArithmeticError(k)
    assert passed[:3] == [9, 13, 17]
    print("certified exponents in [3,100]", passed)
    for k in passed[:4]:
        q = 2**k
        print("q", q, "n", (q - 1)**2 + 3, "f(n)", q * (q - 1) + 4)
    for r in (3, 5):
        print("r", r, "first certified m below 1000",
              [m for m in range(r + 1, 1000)
               if m % 2 == (r == 3) and excludes(m, r)][:10])
