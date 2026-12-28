"""Finite certificate for the two seven-sheeted covers in twisted.tex.

Use right actions and labels 1,...,7 for the nonzero binary vectors. Build
the lifted 2-cell boundaries by subtracting the paths aw and wb directly.
All computations are integral. No library of knots or manifolds is needed.
"""

from collections import Counter
from itertools import permutations

POINTS = tuple(range(1, 8))
IDENTITY = tuple(range(8))


def linear(u, v, w):
    return (0, u, v, u ^ v, w, u ^ w, v ^ w, u ^ v ^ w)


def follow(g, h):
    return tuple(h[i] for i in g)


def inverse(g):
    return tuple(g.index(i) for i in IDENTITY)


def dual(g):
    def pairing(x, y):
        return bin(x & y).count("1") % 2

    return (0,) + tuple(
        next(z for z in POINTS if all(pairing(y, x) == pairing(z, g[x]) for x in POINTS))
        for y in POINTS
    )


def order(g):
    h, k = g, 1
    while h != IDENTITY:
        h = follow(h, g)
        k += 1
    return k


def signed_cycles(g):
    unused = set(POINTS)
    result = []
    while unused:
        x = start = min(unused)
        h, degree = IDENTITY, 0
        while True:
            unused.remove(x)
            h, degree, x = follow(h, g), degree + 1, g[x]
            if x == start:
                break
        # On the three nonzero cosets modulo x, a transposition alone
        # fixes exactly one coset. Each fixed coset has two representatives.
        fixed = sum(h[y] in (y, y ^ x) for y in POINTS if y != x) // 2
        result.append((degree, -1 if fixed == 1 else 1))
    return tuple(sorted(result))


def boundary(a, b):
    word = [(b if i % 2 else a, (-1) ** (29 * i // 149)) for i in range(1, 149)]

    def lift(path):
        counts = [[0] * 14 for _ in POINTS]
        at = IDENTITY
        for generator, sign in path:
            if sign < 0:
                at = follow(at, inverse(generator))
            for i in POINTS:
                column = at[i] - 1 + (7 if generator == b else 0)
                counts[i - 1][column] += sign
            if sign > 0:
                at = follow(at, generator)
        return at, counts

    end_left, left = lift([(a, 1)] + word)
    end_right, right = lift(word + [(b, 1)])
    assert end_left == end_right
    return [[x - y for x, y in zip(r, s)] for r, s in zip(left, right)]


def minor(matrix, columns):
    result = 0
    for p in permutations(columns):
        inversions = sum(v > w for i, v in enumerate(p) for w in p[i+1:])
        term = (-1) ** inversions
        for row, j in zip(matrix, p):
            term *= row[j - 1]
        result += term
    return result


def main():
    a, b = linear(2, 4, 3), linear(2, 7, 6)
    group = {IDENTITY}
    todo = [IDENTITY]
    for g in todo:
        for h in (a, b):
            t = follow(g, h)
            if t not in group:
                group.add(t)
                todo.append(t)
    assert len(group) == 168
    assert all(any(g[1] == 1 and dual(g)[j] != j for g in group) for j in POINTS)
    table = Counter()
    for g in group:
        c = signed_cycles(g)
        assert c == signed_cycles(dual(g))
        table[order(g), c] += 1
    assert len(table) == 5
    for (k, cycles), count in sorted(table.items()):
        print(k, count, cycles)
    for m, columns in [
        (boundary(a, b), (1, 8, 9, 10, 12, 13, 14)),
        (boundary(dual(a), dual(b)), (1, 8, 10, 11, 12, 13, 14)),
    ]:
        d = minor(m, columns)
        assert d == -2
        print(columns, d)
        for row in m:
            print(*(row[j - 1] for j in columns))


if __name__ == "__main__":
    main()
