"""Small independent checks for the graph-labeling notes. Python 3.7+."""
from collections import Counter
from itertools import combinations, permutations, product
from math import sqrt


def isqrt(n):
    t = int(sqrt(n))
    assert t * t <= n < (t + 1) ** 2
    return t


def popcount(n):
    return bin(n).count("1")


def images(edges):
    pairs = list(combinations(range(4), 2))
    graph = [(ord(a) - 97, ord(b) - 97) for a, b in edges.split()]
    return sorted({sum(1 << pairs.index(tuple(sorted((p[a], p[b]))))
                       for a, b in graph) for p in permutations(range(4))})


def distance_checks():
    orbits = [images(w) for w in ("ab ac", "ab ac ad bc", "ab ac ad",
                                   "ab ac bc", "ab ad bc")]
    assert len(set().union(*orbits)) == sum(map(len, orbits))
    pairs = list(combinations(range(5), 2))
    best = sum(min(popcount(u ^ v) for u in orbits[i] for v in orbits[j])
               for i, j in pairs)
    totals = Counter()
    for labeling in product(*orbits):
        observed = sum(popcount(labeling[i] ^ labeling[j]) for i, j in pairs)
        totals[2 * (observed - best)] += 1
    assert min(totals) == 4 and sum(totals.values()) == 27648
    print("Four vertices:", sum(totals.values()), "choices,", totals[4],
          "minimizers, minimum iid loss 4/25")


def nested_tree(a, b, size):
    # The two slopes are sqrt(a)/10 and sqrt(b)/10. Both are irrational.
    def quota(w, t):
        return isqrt(t * t * w) // 10 + 1 if t else 0

    A = [quota(a, t) for t in range(size + 1)]
    B = [quota(b, t) for t in range(size + 1)]
    branches = 0
    tree = [None]
    for t in range(1, size + 1):
        m = t - 1
        if A[t] - A[m] >= B[t] - B[m]:
            children = [m] if m else []
        else:
            branches += 1
            i = next(j for j in range(1, m)
                     if A[j + 1] > A[j] and B[j + 1] == B[j])
            children = [i, m - i]
        x = A[t] - sum(A[c] for c in children)
        z = B[t] - sum(B[c] for c in children)
        assert 0 <= z <= x
        tree.append((x, z, children))

    def visit(t, parent, nodes):
        x, z, children = tree[t]
        k = len(nodes)
        nodes.append((x, z, parent))
        for u in children:
            visit(u, k, nodes)

    # Check every connected set, without using the subtree quota argument.
    subsets = 0
    for t in range(1, min(size, 10) + 1):
        nodes = []
        visit(t, -1, nodes)
        assert len(nodes) == t
        for mask in range(1, 1 << t):
            x = z = roots = 0
            for i, (u, v, p) in enumerate(nodes):
                if mask & (1 << i):
                    x += u
                    z += v
                    roots += p < 0 or not (mask & (1 << p))
            if roots == 1:
                subsets += 1
                assert x <= A[popcount(mask)] and z <= B[popcount(mask)]
    return branches, subsets


def tree_checks():
    values = [v for v in range(2, 141, 3) if isqrt(v) ** 2 != v]
    pairs = [(a, b) for a in values for b in values if b < min(a, 100)]
    results = [nested_tree(a, b, 100) for a, b in pairs]
    branches, subsets = map(sum, zip(*results))
    assert branches > 0
    print("Nested trees:", len(pairs), "slope pairs through size 100,",
          branches, "splits,", subsets, "connected sets through size 10")


if __name__ == "__main__":
    distance_checks()
    tree_checks()
