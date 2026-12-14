"""Check signed score cancellations and the coefficient expansion."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, factorial, fsum


def poisson(k, x):
    return 0 if k < 0 else exp(-x) * x**k / factorial(k)


def shift(f, m, x):
    return fsum(v * (-1)**(m - j) * comb(m, j) * poisson(k - j, x)
                for k, v in enumerate(f)
                for j in range(min(k, m) + 1))


def joint(f, x, y, z):
    return fsum(a * b * poisson(k - t, x - z) * poisson(l - t, y - z)
                * poisson(t, z)
                for k, a in enumerate(f) for l, b in enumerate(f)
                for t in range(min(k, l) + 1))


def exact(f, rows, n):
    def score(pair):
        return sum(f[k] if k < len(f) else 0 for k in pair)
    counts = Counter(tuple(map(sum, zip(*s))) for s in product(rows, repeat=n))
    mean = sum(Q(c * score(p), len(rows)**n) for p, c in counts.items())
    return sum(Q(c, len(rows)**n) * (score(p) - mean)**2 for p, c in counts.items())


def fixed_pair(f, n, p, q, c):
    # Coefficients from the four possible outcomes for a row.
    ans = Q(0)
    for k, a in enumerate(f):
        for l, b in enumerate(f):
            for t in range(max(0, k + l - n), min(k, l) + 1):
                mult = comb(n, t) * comb(n - t, k - t) * comb(n - k, l - t)
                ans += (a * b * mult * c**t * (p - c)**(k - t)
                        * (q - c)**(l - t) * (1 - p - q + c)**(n - k - l + t))
    return ans


def check():
    scores = [(1,), (0, 1), (0, 0, 1), (1, -1, 2), (3, 2, 1), (0, 1, 2, 3)]
    setups = 0
    for rows in product(list(product(range(2), repeat=2)), repeat=3):
        p, q = [Q(sum(x), 3) for x in zip(*rows)]
        c = Q(sum(a*b for a, b in rows), 3)
        for f in scores:
            for n in (3, 5):
                pairs = [(p, p, p), (p, q, c), (q, p, c), (q, q, q)]
                second = sum(fixed_pair(f, n, *triple) for triple in pairs)
                mean = sum(v * comb(n, k) * u**k * (1-u)**(n-k)
                           for u in (p, q) for k, v in enumerate(f))
                assert second - mean**2 == exact(f, rows, n)
                x, y, z = (float(n*u) for u in (p, q, c))
                direct = (joint(f, x, x, x) + 2 * joint(f, x, y, z)
                          + joint(f, y, y, y) - (shift(f, 0, x) + shift(f, 0, y))**2)
                orders = []
                for m in range(1, 61):
                    a, b = shift(f, m, x), shift(f, m, y)
                    v = (x**m * a*a + y**m * b*b + 2*z**m * a*b) / factorial(m)
                    assert v >= -1e-12
                    orders.append(v)
                assert abs(fsum(orders) - direct) < 1e-11
                correction = (x*shift(f, 1, x) + y*shift(f, 1, y))**2 / n
                assert orders[0] >= correction - 1e-12
                setups += 1
    print(setups, "exact fixed-sample checks and Poisson variance comparisons")
    print(setups * 60, "Poisson orders tested")


if __name__ == "__main__":
    check()
