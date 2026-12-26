"""Exact finite checks for convex pentagons with a mutually avoiding core."""

from itertools import combinations, product
from functools import reduce
from operator import mul


def prod(values):
    return reduce(mul, values, 1)


def chain_sign(i, j, k):
    # Increasing labels run through the upper cup, then the lower cap.
    assert i < j < k < 8
    return (-1) ** sum(v >= 4 for v in (i, j, k))


def check_local():
    """Extend the ordered double chain, allowing every compatible sign pattern."""
    vertices = range(8)
    signs = {q: chain_sign(*q) for q in combinations(vertices, 3)}
    pairs = [(i, j) for j in vertices for i in range(j)]
    tests = {p: [] for p in pairs}
    for i, j, k in combinations(vertices, 3):
        tests[j, k].append((0, (i, j, k)))
    for block in combinations(vertices, 4):
        for u in block:
            v = [a for a in block if a != u]
            last = max((tuple(sorted((u, a))) for a in v), key=lambda p: p[::-1])
            tests[last].append((1, (u, *v)))

    def orient(i, j, k):
        parity = (i > j) + (j > k) + (i > k)
        return (-1) ** parity * signs[tuple(sorted((i, j, k)))]

    def feasible(t, block):
        a, b, c = block[:3]
        if t == 0:
            return not (orient(a, b, 8) == orient(b, c, 8) ==
                        orient(c, a, 8) == -orient(a, b, c))
        d = block[3]
        return not (orient(a, b, c) * orient(a, d, 8) ==
                    -orient(a, b, d) * orient(a, c, 8) ==
                    orient(a, b, 8) * orient(a, c, d))

    def convex(five):
        return all(prod(signs[t] for t in combinations(q, 3)) > 0
                   for q in combinations(sorted(five), 4))

    counts = [0] * 29
    hist = {}
    options = [(*p, 8) for p in product(*[(i, 7-i) for i in range(4)])]

    def extend(d):
        counts[d] += 1
        if d == len(pairs):
            number = sum(map(convex, options))
            assert number > 0
            hist[number] = hist.get(number, 0) + 1
            return
        i, j = pairs[d]
        for value in (-1, 1):
            signs[i, j, 8] = value
            if all(feasible(*test) for test in tests[i, j]):
                extend(d + 1)
        del signs[i, j, 8]

    extend(0)
    assert counts[-1] == 508
    print("Prefixes", counts)
    print("Transversal counts", sorted(hist.items()))


POINTS = [
    (-232373, 72194), (-283645, 92825), (-188292, 54449), (-155194, 41146),
    (38974, 41594), (93703, 43004), (96461, 44512), (141852, 103479),
    (-144072, -267928), (-837, -81915), (32648, -45306), (37809, -41957),
    (38220, -41711), (54674, -42705), (56532, -44567), (58883, -45511),
    (91030, -58471),
]


def det(a, b, c):
    return (b[0]-a[0]) * (c[1]-a[1]) - (b[1]-a[1]) * (c[0]-a[0])


def hull_size(points):
    def scan(seq):
        result = []
        for z in seq:
            while len(result) > 1 and det(result[-2], result[-1], z) < 0:
                result.pop()
            result.append(z)
        return len(result) - 1
    seq = sorted(points)
    return scan(seq) + scan(reversed(seq))


def check_example():
    assert all(det(*t) for t in combinations(POINTS, 3))
    degrees = [0] * len(POINTS)
    count = 0
    for indices in combinations(range(len(POINTS)), 5):
        points = [POINTS[i] for i in indices]
        convex = hull_size(points) == 5
        assert convex == all(prod(det(*t) for t in combinations(q, 3)) > 0
                             for q in combinations(points, 4))
        if convex:
            count += 1
            for i in indices:
                degrees[i] += 1
    assert count == 195 and max(degrees) == 65
    print("Pentagons", count, "Incidences", degrees)


if __name__ == "__main__":
    check_local()
    check_example()
