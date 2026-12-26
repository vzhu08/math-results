"""Small exact checks for the three cycle counts. Standard Python, no site task."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from functools import lru_cache, reduce
from math import factorial
from operator import mul


def prod(values):
    return reduce(mul, values, 1)


def cycles(p):
    seen = set()
    count = 0
    for j in range(len(p)):
        if j in seen:
            continue
        count += 1
        while j not in seen:
            seen.add(j)
            j = p[j]
    return count


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def direct(x, y, z, shift):
    rev = inverse(shift)
    return sum(
        x**cycles(p)
        * y**cycles(tuple(p[i] for i in shift))
        * z**cycles(tuple(p[i] for i in rev))
        for p in permutations(range(len(shift)))
    )


def histogram(a, b, c, shift, check_fibers=False):
    k = len(shift)
    back = inverse(shift)
    total = checked = 0
    for word in product(product(range(a), range(b), range(c)), repeat=k):
        twisted = tuple(
            (word[i][0], word[back[i]][1], word[shift[i]][2]) for i in range(k)
        )
        h = Counter(word)
        count = prod(factorial(n) for n in h.values()) if h == Counter(twisted) else 0
        if check_fibers:
            assert count == sum(
                tuple(word[i] for i in p) == twisted for p in permutations(range(k))
            )
            checked += 1
        total += count
    return total, checked


def test_words():
    fibers = totals = 0
    for k in range(6):
        for shift in permutations(range(k)):
            for colors in [(0, 2, 1), (1, 1, 1), (1, 2, 3), (2, 1, 2)]:
                number, checked = histogram(*colors, shift, check_fibers=(k <= 3))
                assert number == direct(*colors, shift)
                fibers += checked
                totals += 1
    for k in range(1, 6):
        shift = tuple((i + 1) % k for i in range(k))
        number, checked = histogram(2, 2, 2, shift, check_fibers=(k <= 4))
        assert number == direct(2, 2, 2, shift)
        fibers += checked
        totals += 1
    print(f"Histogram checks: {totals} totals, {fibers} individual fibers")


def trace_terms(k, b, c):
    # Diagonal sum of a matrix power. A monomial is a tuple of sorted edges.
    vertices = tuple(product(range(b), range(c)))
    terms = Counter()
    for path in product(vertices, repeat=k):
        edges = [((v, r), (u, s)) for (u, r), (v, s) in zip(path, path[1:] + path[:1])]
        terms[tuple(sorted(edges))] += 1
    return terms


def coefficients(k, b, c):
    # First build H = 1-det(I-Z) by its nonempty principal minors.
    vertices = tuple(product(range(b), range(c)))
    H = {}
    for n in range(1, min(k, b*c) + 1):
        for rows in combinations(vertices, n):
            for cols in permutations(rows):
                inversions = sum(i > j for i, j in combinations(cols, 2))
                H[tuple(zip(rows, cols))] = (-1)**(n + 1 + inversions)

    @lru_cache(None)
    def power(q, m):
        if m == 0:
            return int(not q)
        if m > len(q):
            return 0
        answer = 0
        distinct = sorted(set(q))
        for n in range(1, min(len(q)-m+1, len(distinct)) + 1):
            for term in combinations(distinct, n):
                if term in H:
                    rest = list(q)
                    for e in term:
                        rest.remove(e)
                    answer += H[term] * power(tuple(rest), m-1)
        return answer

    P = trace_terms(k, b, c)
    return [sum(count * prod(factorial(n) for n in Counter(q).values()) * power(q, m)
                for q, count in P.items()) for m in range(k + 1)]


def evaluate(numbers, x):
    return sum(Fraction(t, factorial(m)) * prod(x+j for j in range(m))
               for m, t in enumerate(numbers))


def test_determinant():
    count = 0
    for b, c, max_k in [(0, 1, 3), (1, 1, 7), (1, 3, 5), (2, 2, 6), (2, 3, 4)]:
        for k in range(1, max_k + 1):
            shift = tuple((i + 1) % k for i in range(k))
            coeffs = coefficients(k, b, c)
            for x in list(range(-2, k+1)) + [Fraction(3, 5)]:
                assert evaluate(coeffs, x) == direct(x, b, c, shift)
                count += 1
    print(f"Determinant pairings: {count} exact values")
    print("k=4, B=C=2, rising factorial basis divided by m!:", coefficients(4, 2, 2))


if __name__ == "__main__":
    test_words()
    test_determinant()
