"""Check straightening against every alternating test polynomial in a box.

Python 3.8+. Coefficients are integers. Each comparison is simultaneous for
all alternating test polynomials, since the calculation below keeps a signed
coefficient for each orbit of monomials with distinct exponents.
"""

from collections import defaultdict
from itertools import combinations
from random import Random


def product_coefficients(target, factors):
    terms = {target: 1}
    for factor in factors:
        result = defaultdict(int)
        for degrees, a in terms.items():
            for shift, b in factor:
                if b and all(degrees[i] >= k for i, k in shift):
                    residual = list(degrees)
                    for i, k in shift:
                        residual[i] -= k
                    result[tuple(residual)] += a * b
        terms = {t: a for t, a in result.items() if a}
    orbit = defaultdict(int)
    for degrees, a in terms.items():
        if len(set(degrees)) == len(degrees):
            inversions = sum(i > j for i, j in combinations(degrees, 2))
            orbit[tuple(sorted(degrees))] += (-1)**inversions * a
    return {t: a for t, a in orbit.items() if a}


def sides(d, s, p, w, c):
    r = len(c)
    v = [0] * (len(p) + len(w) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(w):
            v[i+j] += a*b
    left, right = [], []
    for j in range(r):
        base = [(((j, k),), a) for k, a in enumerate(p)]
        left.append([((), 1)] + [(((j, d+k),), -a) for k, a in enumerate(w)])
        for i in range(j):
            left.append(base + [(((j, d), (i, k)), -a) for k, a in enumerate(v)])
        right.extend([base + [(((j, d),), -c[j])]] * j)
    target = tuple(s + d*j for j in range(r))
    return product_coefficients(target, left), product_coefficients(target, right)


if __name__ == "__main__":
    rng = Random(5219)

    def draw(n):
        return [rng.randrange(-2, 3) for _ in range(n)]

    count = nonzero = 0
    for r in range(5):
        for d in range(1, 4):
            for s in range(d):
                for _ in range(10):
                    left, right = sides(d, s, draw(5), draw(3), draw(r))
                    assert left == right
                    count += 1
                    nonzero += bool(right)
    # At s = d the exceptional last term can reach the target.
    assert sides(2, 2, [1], [1], [0]) == ({(0,): -1, (2,): 1}, {(2,): 1})
    print(count, "coefficient comparisons passed,", nonzero, "nonzero")
