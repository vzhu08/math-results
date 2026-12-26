"""Cross-check Cigler's inverse column, marked intervals and their potential rows."""
from math import factorial
from fractions import Fraction
from collections import Counter


def comb(n, k):
    if k > n:
        return 0
    return factorial(n) // (factorial(k) * factorial(n - k))


def prefix(nmax):
    row = {1: 1}
    c = [Fraction(1)]
    counts = [1]
    for n in range(1, nmax + 1):
        col = sum((-1)**j * comb(2*n + 1 - j, j) * c[j] for j in range(n))
        c.append((-1)**(n + 1) * col / (n + 1))
        row = {
            i: sum(min(i, j) * (n + 1 - max(i, j)) * v for j, v in row.items())
            for i in range(1, n + 1)
        }
        counts.append(row[1])
        assert c[n] * factorial(n + 1) == row[1]
        for k in range(n + 2):
            z = sum((-1)**r * comb(k + r, 2*r + 1) * c[n - r] for r in range(n + 1))
            assert z * factorial(n + 1) == row.get(k, 0)
    return counts


def intervals(nmax):
    row = {1: 1}
    counts = [1]
    for n in range(1, nmax + 1):
        new = Counter()
        for a in range(1, n + 1):
            for b in range(a, n + 1):
                factor = sum(row.get(t, 0) for t in range(a, b + 1))
                for i in range(a, b + 1):
                    new[i] += factor
        row = new
        counts.append(row[1])
    return counts


if __name__ == '__main__':
    d = prefix(38)
    assert d == intervals(38)
    print('Inverse solve, interval enumeration, Green matrix and all row values agree through n=38.')
    print(d[:11])
