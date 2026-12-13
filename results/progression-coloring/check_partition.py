"""Exact finite checks for the progression-free partition. Python 3.7+."""

from itertools import combinations, combinations_with_replacement, product
from math import gcd


def rank(rows):
    """Rank over Q by integer elimination."""
    basis = {}
    for row in rows:
        v = list(row)
        for j in sorted(basis):
            if v[j]:
                b = basis[j]
                v = [b[j]*x-v[j]*y for x, y in zip(v, b)]
        for j, x in enumerate(v):
            if x:
                g = 0
                for t in v:
                    g = gcd(g, t)
                basis[j] = [t//g for t in v]
                break
    return len(basis)


def features(points, degree):
    # Indicator monomials on binary entries are square-free.
    n = len(points[0])
    cols = list(zip(*points))
    values = [tuple(1 for _ in points)]
    seen = set(values)
    for d in range(1, degree+1):
        for positions in combinations(range(n), d):
            v = cols[positions[0]]
            for i in positions[1:]:
                v = tuple(x*y for x, y in zip(v, cols[i]))
            if any(v) and v not in seen:
                values.append(v)
                seen.add(v)
    return values


def has_isolated(rows, r):
    # A row-space vector supported on one position certifies
    # that the corresponding column is outside all the others.
    n = len(rows[0])
    return r == n or any(
        rank(rows + [tuple(int(i == j) for i in range(n))]) == r
        for j in range(n))


def moments():
    points = list(product((0, 1), repeat=3))
    checked = surviving = 0
    for r in (2, 3, 4):
        for choice in combinations_with_replacement(points, 2*r):
            checked += 1
            if rank(features(choice, 1)) > r:
                rows = features(choice, 2)
                assert has_isolated(rows, rank(rows))
            else:
                surviving += 1
    return checked, surviving


def paired_cubes(j):
    # A small integer model on two Boolean cubes. Use every pair
    # with nonzero steps in Z/5 for j=2 and a prescribed grid of
    # actual binary digit vectors with linear collisions for j=2,3.
    omega = list(product((0, 1), repeat=j))
    formal = [(1,)+w+(0,)*(j+1) for w in omega]
    formal += [(0,)*(j+1)+(1,)+w for w in omega]
    form_rows = list(zip(*formal))
    counts = [0]*4

    def cube(x, steps, n):
        return tuple((x+sum(a*b for a, b in zip(w, steps))) % n for w in omega)

    def check(a, b):
        nums = a+b
        width = max(nums).bit_length()
        v = [tuple((x >> i) & 1 for i in range(width)) for x in nums]
        data = features(v, 1)
        defect = rank(data+form_rows)-rank(data)
        counts[min(defect, 3)] += 1
        if defect <= 2:
            tests = features(v, j)
            if defect <= 1:
                assert has_isolated(tests, rank(tests))
            else:
                assert rank(tests) >= 2**j+2

    if j == 2:
        cubes = [cube(x, h, 5) for x in range(5)
                 for h in product(range(1, 5), repeat=j)]
        for a, b in product(cubes, repeat=2):
            check(a, b)
    n = 2**(2*j+5)
    first = [2**i for i in range(j)]
    a = cube(0, first, n)
    extra = 2**(2*j+2)
    for start in (0, extra):
        for h in product((1, 2, 3, 2**j, 2**(j+1), 2**(j+2)), repeat=j):
            check(a, cube(start, h, n))
    for base, common in product((1, 2), (1, 2, 4)):
        h = [base]*2 + first[2:]
        check(cube(0, h, n), cube(extra, [common*16]*2+[64]*(j-2), n))
    assert min(counts[:3]) > 0
    return counts


def bins(n, nodes, weights, m):
    # Check the circle lifting implication, including repeated terms.
    h = nodes[-1]
    total = repeat = nonconstant = 0
    for step in range(n):
        for x in range(n):
            terms = [(x+a*step) % n for a in nodes]
            sums = {}
            for w, t in zip(weights, terms):
                col = 4*h*m*t//n
                sums[col] = sums.get(col, 0) + w
            if any(sums.values()):
                continue
            lifts = [m*t % n for t in terms]
            assert all((y-lifts[0])*nodes[1] == (lifts[1]-lifts[0])*a
                       for y, a in zip(lifts, nodes))
            total += 1
            repeat += step != 0 and len(set(terms)) < len(nodes)
            nonconstant += lifts[0] != lifts[1]
    return total, repeat, nonconstant


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    print("Four terms", *bins(547, (0, 1, 2, 3), (-1, 3, -3, 1), 6))
    # The step n/2 collapses symmetric nodes in the second pattern.
    print("Repeated nodes possible", *bins(720, (0, 1, 5, 6), (-2, 3, -3, 2), 60))
    print("Moment multisets, within rank bound", *moments())
    for j in (2, 3):
        print("Cube dimension, counts by defect 0,1,2,3+", j, *paired_cubes(j))
