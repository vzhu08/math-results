"""Finite checks for the prime-square step in Section 6 of kohn.tex."""

from fractions import Fraction
from itertools import count, islice


def choose(n, k):
    if n < k:
        return 0
    value = 1
    for i in range(1, k + 1):
        value = value * (n - i + 1) // i
    return value


def sphere(n, p, q):
    def words(a):
        return choose(a + n - 1, n - 1)
    return words(p) * words(q) - words(p - 1) * words(q - 1)


def circle(n, p, q):
    # U(1) acts on n+1 coordinates with n weights 1 and one weight -1.
    # Choose normal monomials omitting x_last or y_last.
    if min(p, q) < 0 or (p - q) % 2:
        return 0
    return choose((p + q) // 2 + n - 1, n - 1) * choose(min(p, q) + n - 1, n - 1)


def cyclic(n, p, q, order):
    # Independent enumeration by exponents i,j on the last two variables.
    def count_all(u, v):
        return sum(choose(u - i + n - 1, n - 1) * choose(v - j + n - 1, n - 1)
                   for i in range(u + 1) for j in range(v + 1)
                   if (u - v - 2 * (i - j)) % order == 0)
    return count_all(p, q) - count_all(p - 1, q - 1)


def divisors(m):
    a = 1
    while a * a <= m:
        if m % a == 0:
            yield a
            if a * a != m:
                yield m // a
        a += 1


def interpolate(xs, ys, t):
    total = Fraction()
    for a, y in zip(xs, ys):
        v = Fraction(y)
        for b in xs:
            if b != a:
                v *= Fraction(t - b, a - b)
        total += v
    return total


def degree(xs, ys):
    a = list(map(Fraction, ys))
    for j in range(1, len(a)):
        a = [(v - u) / (xs[i + j] - xs[i]) for i, (u, v) in enumerate(zip(a, a[1:]))]
        if not any(a):
            return j - 1
    raise AssertionError("need more points")


def test(n):
    for p in range(10):
        for q in range(10):
            assert cyclic(n, p, q, 19) == circle(n, p, q)
    b = n + 1
    D = b * (b + n)
    primes = list(islice(
        (p for p in count(D + n + 1) if len(list(divisors(p))) == 2), 2 * n + 2))
    degrees = []
    for d, h in ((n, sphere), (n + 1, circle)):
        def mult(m):
            return sum(h(n, a - d + 1, m // a) for a in divisors(m) if a >= d - 1)
        row = [mult(D * p) for p in primes]
        assert degree(primes, row) == n - 1
        balanced = []
        for p in primes:
            unbalanced = interpolate(primes[:n], row[:n], p * p)
            remainder = mult(D * p * p) - unbalanced
            assert remainder == sum(h(n, a * p - d + 1, (D // a) * p) for a in divisors(D))
            balanced.append(remainder)
        degrees.append(degree(primes, balanced))
    assert degrees == [2 * n - 3, 2 * n - 2]
    return degrees


if __name__ == "__main__":
    for n in range(2, 7):
        print(n, test(n))
