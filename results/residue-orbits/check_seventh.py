"""Exact finite tests for the seventh term. Python 3.12, SymPy 1.14."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod

from sympy import divisors, factorint, mobius, primerange


def f(s):
    return (2 - s)**3 - 7 * (2 - s) + 7


def term(p, q, m):
    x, y = 0, 1
    for _ in range(m):
        x, y = y, p * y - q * x
    return x


def local():
    for p, orders in ((5, {5, 7}), (11, {11, 13})):
        assert {1 + sum((y*y - x**3 + 7*d*d*x - 7*d**3) % p == 0
                        for y in range(p) for x in range(p))
                for d in range(1, p)} == orders
    for p in primerange(2, 200):
        roots = sum(f(s) % (p*p) == 0 for s in range(p*p))
        assert roots == (3 if p % 7 in (1, 6) else 0)


def multiples():
    # Multiples of (39,169) on the d=13 twist.
    d = 13
    x0, y0 = Fraction(39), Fraction(169)
    x, y = x0, y0
    good = []
    for i in range(1, 22):
        assert y*y == x**3 - 7*d*d*x + 7*d**3
        s = 2 - x/d
        if s < Fraction(1, 4) and s.numerator % 2 and gcd(s.denominator, 2*d) == 1:
            p, q = isqrt(s.denominator), s.numerator
            assert p*p == s.denominator
            u = p**3 * y / d**2
            assert u.denominator == 1 and term(p, q, 7) == d*u*u
            good.append((i, p, q))
        slope = ((3*x*x-7*d*d)/(2*y) if i == 1 else (y-y0)/(x-x0))
        z = slope*slope - x - x0
        x, y = z, slope*(x-z)-y
    assert good[:3] == [(1, 1, -1), (3, 17, -237), (5, 4237, -21701213)]
    return len(good)


def count(y):
    values, classes, exact, divisible = Counter(), Counter(), Counter(), Counter()
    for p in range(1, 2*y+1, 2):
        for q in range((p*p-1)//4 - 1, -y*y-1, -2):
            if gcd(p, q) != 1:
                continue
            n = term(p, q, 7)
            if n > y**6:
                break
            assert n == p**6*f(Fraction(q, p*p))
            z = 3*p*term(p, q, 6)
            if isqrt(z)**2 == z:
                assert p % 3 == 0
            fs = factorint(n)
            assert all(r == 7 or r % 7 in (1, 6) for r in fs)
            u = prod(int(r)**(e//2) for r, e in fs.items())
            assert u % 7
            classes[n//(u*u)] += 1
            values[n] += 1
            exact[u] += 1
            for j in divisors(u):
                assert n % (j*j) == 0
                divisible[j] += 1
    inverse = Counter()
    for j, freq in divisible.items():
        for a in divisors(j):
            inverse[a] += freq * int(mobius(j//a))
    assert all(exact[u] == inverse[u] for u in set(exact) | set(inverse))
    for j in (1, 2, 3, 7, 13, 29, 41, 49, 169):
        assert divisible[j] == sum(m for n, m in values.items() if n % (j*j) == 0)
    assert classes[13] >= 2
    return sum(exact.values()), len(values), len(classes), exact[1], max(exact)


if __name__ == "__main__":
    local()
    assert term(3, 1, 6) == 144
    for d in range(1, 200, 2):
        for k in (1, 3, 5):
            t = d*k*k
            p, a, b = 3*t, (3*t*t+1)//2, (3*t*t-1)//2
            q = p*p-2*a*a
            assert q % 2 and p*p > 4*q and gcd(p, q) == 1
            assert term(p, q, 6) == d*(6*k*a*b)**2
    print("Admissible multiples among the first 21:", multiples())
    print("Y, inputs, values, classes, squarefree inputs, max u")
    for height in (25, 45):
        print(height, *count(height))
