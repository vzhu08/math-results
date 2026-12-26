"""Exact small checks for the tree and walk interpretation of MO 456764."""

from collections import Counter
from fractions import Fraction
from itertools import product
from functools import reduce
from math import factorial
from operator import mul as times


def comb(n, k):
    return factorial(n) // (factorial(k) * factorial(n - k))


def prod(seq):
    return reduce(times, seq, 1)


def bernoulli(limit):
    values = [Fraction(1)]
    for n in range(1, limit + 1):
        values.append(-sum(comb(n + 1, j) * b for j, b in enumerate(values)) / (n + 1))
    return values


def increasing_trees(edges):
    # The vertex labels are 0,...,edges. Each positive label has a smaller parent.
    counts = Counter()
    for parents in product(*(range(i) for i in range(1, edges + 1))):
        degrees = Counter(parents)
        if all(d <= 2 for d in degrees.values()):
            counts[sum(d == 2 for d in degrees.values())] += 1
    return counts


def insert(edges):
    counts = [1]
    for r in range(edges):
        counts = [(j + 1) * v + (r + 2 - 2 * j) * counts[j - 1] if j else v
                  for j, v in enumerate(counts + [0])][: (r + 1) // 2 + 1]
    return counts


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def powers(a, k):
    result = [identity(len(a))]
    for _ in range(k):
        result.append(mul(result[-1], a))
    return result


def identity(m):
    return [[int(i == j) for j in range(m)] for i in range(m)]


def kernels(n):
    m = max(n - 1, 0) // 2
    v = range(1, m + 1)
    g = [[min(i, j) * (n - 2 * max(i, j)) for j in v] for i in v]
    x = [[2 * t for t in row] for row in g]
    y = [[4 * t - n * (i == j) for j, t in enumerate(row)] for i, row in enumerate(g)]
    assert all(t >= 0 for row in y for t in row)
    # Restrict the second difference to antisymmetric vectors.
    d = [[(2 + (n % 2 if i == m else 0)) * (i == j) - (abs(i-j) == 1)
          for j in v] for i in v]
    assert mul(d, g) == [[n * (i == j) for j in v] for i in v]
    return x, y


def check():
    top = 12
    b = bernoulli(2 * top)
    classes = {k: insert(2 * k - 2) for k in range(1, top + 1)}
    enumerated = 0
    for r in range(9):
        actual = increasing_trees(r)
        counts = insert(r)
        assert actual == Counter(dict(enumerate(counts)))
        enumerated += sum(actual.values())
    signed = direct = 0
    for n in range(31):
        x, y = kernels(n)
        xp, yp = powers(x, top), powers(y, top)
        vertices = range(len(x))
        for k, classes_k in classes.items():
            score = 0
            for j, size in enumerate(classes_k):
                walks = sum(xp[j+1][u][v] * yp[k-1-j][v][u]
                            for u in vertices for v in vertices)
                if n <= 11 and k <= 5:
                    word = [x] * (j + 1) + [y] * (k - 1 - j)
                    assert walks == sum(prod(w[path[i]][path[(i+1) % k]]
                                             for i, w in enumerate(word))
                                       for path in product(vertices, repeat=k))
                    direct += 1
                score += n * size * walks
            if n % 2 == 0:
                score += (n // 2)**(k + 1) * classes_k[-1]
            for a in {n, -n}:
                lhs = a**(k + 1) * (a**(2*k) - 1) * b[2*k] / (2*k)
                sign = (-1)**(k - 1) * (-1 if a < 0 else 1)**(k + 1)
                assert lhs == sign * score, (a, k, lhs, sign * score)
                signed += 1
            if n in (2, 3, 4, 5, 6) and k == 2:
                print("n =", n, "k =", k, "objects =", score)
    print(enumerated, "trees,", direct, "explicit walk totals,",
          signed, "signed Bernoulli values,", 31, "matrix identities")


if __name__ == "__main__":
    check()
