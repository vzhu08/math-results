"""Finite checks for the regular alignment subroutines. Python 3.7+."""
from itertools import combinations, permutations
from random import Random
from regular import (TrialFailure, align_regular, align_sparse_regular, common_path,
                     hamilton,
                     paths, rotate, trial)


def score(g, h, p):
    assert sorted(p) == list(range(len(g)))
    return sum(j in g[i] and p[j] in h[p[i]] for i, j in combinations(range(len(g)), 2))


def cycles(rng):
    seen = found = 0
    for n in range(3, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            g = [set() for _ in range(n)]
            for b, (i, j) in enumerate(edges):
                if mask >> b & 1:
                    g[i].add(j)
                    g[j].add(i)
            seen += 1
            try:
                p = hamilton(g, set(range(n)), rng)
            except TrialFailure:
                continue
            assert sorted(p) == list(range(n))
            assert all(p[i - 1] in g[x] for i, x in enumerate(p))
            found += 1
    # A sparse expansion test of the actual rotation records.
    rotations = 0
    for _ in range(300):
        n = rng.randrange(6, 40)
        p = list(range(n))
        r = {i: set() for i in p}
        for i, j in combinations(p, 2):
            if j == i + 1 or rng.random() < 1 / n:
                r[i].add(j)
                r[j].add(i)
        kind, result = rotate(r, p)
        if kind == "records":
            ends = set(result)
            outside = set.union(*(r[x] for x in ends)) - ends
            assert all(x + 1 in ends or x - 1 in ends for x in outside)
            for x, path in result.items():
                assert sorted(path) == p and path[0] == 0 and path[-1] == x
                assert all(v in r[u] for u, v in zip(path, path[1:]))
            rotations += 1
    print("Hamilton routine:", seen, "graphs,", found, "cycles returned,",
          rotations, "endpoint closures checked")


def relations(rng):
    for _ in range(150):
        g = [set() for _ in range(10)]
        for i, j in combinations(range(10), 2):
            if rng.random() < 0.3:
                g[i].add(j)
                g[j].add(i)
        a = rng.sample(range(10), 4)
        fresh = set(range(10)) - set(a)
        for t in (1, 2, 3):
            reference = set()
            for i, j in combinations(range(len(a)), 2):
                for q in permutations(fresh, t):
                    word = (a[i],) + q + (a[j],)
                    if all(v in g[u] for u, v in zip(word, word[1:])):
                        reference.add(((i, j), q))
            assert reference == {(ij, tuple(q)) for ij, q in paths(g, a, fresh, t)}
    print("All simple anchor paths verified in 450 cases")


def paired(rng):
    def oracle(g, a, free, t):
        return {((i, j), q)
                for i, j in combinations(range(len(a)), 2)
                for q in permutations(free, t)
                if q[0] in g[a[i]] and q[-1] in g[a[j]]
                and all(y in g[x] for x, y in zip(q, q[1:]))}

    yes = no = unequal = 0
    for case in range(150):
        g, h = [set() for _ in range(11)], [set() for _ in range(11)]
        for i, j in combinations(range(11), 2):
            for rows, density in ((g, 0.4), (h, (case % 5) / 10)):
                if rng.random() < density:
                    rows[i].add(j)
                    rows[j].add(i)
        a, b = rng.sample(range(11), 5), rng.sample(range(11), 5)
        left, right = set(range(11)) - set(a), set(range(11)) - set(b)
        for t in (2, 3):
            u, v = oracle(g, a, left, t), oracle(h, b, right, t)
            shared = {i for i, _ in u} & {i for i, _ in v}
            unequal += len(u) != len(v)
            try:
                x, y = common_path(g, h, a, b, left, right, t)
            except TrialFailure:
                assert not shared
                no += 1
            else:
                assert any((i, tuple(x)) in u and (i, tuple(y)) in v for i in shared)
                yes += 1
    assert min(yes, no, unequal) > 0
    print("Independent paired oracle:", yes, "hits,", no, "misses,",
          unequal, "unequal witness counts")


def band(n, radius, rng):
    p = rng.sample(range(n), n)
    g = [set() for _ in range(n)]
    for x in range(n):
        for j in range(1, radius + 1):
            a, b = p[x], p[(x + j) % n]
            g[a].add(b)
            g[b].add(a)
    return g


def pipeline(rng):
    done = 0
    for _ in range(15):
        g, h = band(120, 41, rng), band(120, 41, rng)
        try:
            p, count = trial(g, h, 10, rng)
        except TrialFailure:
            continue
        assert count > 0 and score(g, h, p) >= len(g) + count
        done += 1
    assert done >= 8
    n = 1024
    g, h = band(n, 180, rng), band(n, 180, rng)
    p, z = align_regular(g, h, rng)
    assert score(g, h, p) == z >= score(g, h, list(range(n)))
    print("Direct trials:", done, "of 15 completed, outer driver checked at n = 1024")


if __name__ == "__main__":
    rng = Random(221066)
    cycles(rng)
    relations(rng)
    pipeline(rng)
    for n in range(5, 36):
        radius = max(1, (n - 2) // 4)
        g, h = band(n, radius, rng), band(n, radius, rng)
        p, z = align_sparse_regular(g, h, rng)
        assert score(g, h, p) == z >= score(g, h, range(n))
    print("Both algorithms compared on 31 small regular pairs")
    paired(rng)
