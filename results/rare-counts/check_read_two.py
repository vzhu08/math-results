"""Exact Walsh expansion and labeled matching check on complete graphs."""
from itertools import combinations, product
from random import Random


def check(n, family):
    # Each edge is an independent fair bit used by its two endpoints.
    edges = list(combinations(range(n), 2))
    L = 1 << len(edges)
    k = 1 << (n - 1)
    incident = [[b for b, e in enumerate(edges) if i in e] for i in range(n)]
    rng = Random(451 + n)
    if family == "degree":
        tables = [[int(bin(x).count("1") >= n - 2) for x in range(k)]
                  for i in range(n)]
    else:
        tables = [[rng.randrange(2) for x in range(k)] for i in range(n)]

    def project(x, i):
        return sum(((x >> b) & 1) << j for j, b in enumerate(incident[i]))

    def walsh(f):
        return [sum((-1)**bin(t & x).count("1") * f[x] for x in range(k))
                for t in range(k)]

    w = list(map(walsh, tables))
    assert all(sum(b*b for b in a) == k*a[0] for a in w)
    freq = [0]*(1 << n)
    for x in range(L):
        mask = sum(tables[i][project(x, i)] << i for i in range(n))
        freq[mask] += 1
    means = [a[0] for a in w]
    cov = {}
    for bit, (i, j) in enumerate(edges):
        c = w[i][project(1 << bit, i)] * w[j][project(1 << bit, j)]
        joint = sum(a for mask, a in enumerate(freq) if mask >> i & mask >> j & 1)
        assert k*k*joint == L*(c + means[i]*means[j])
        cov[i, j] = cov[j, i] = c

    def match(v):
        if not v:
            return 1
        i, rest = v[0], v[1:]
        return means[i]*match(rest) + sum(
            cov[i, j]*match([h for h in rest if h != j]) for j in rest)

    total = [0]*(1 << n)
    matching = [0]*(1 << n)
    for subgraph in range(L):
        idx = [project(subgraph, i) for i in range(n)]
        used = sum(1 << i for i, t in enumerate(idx) if t)
        free = ((1 << n) - 1) ^ used
        opt = free
        while True:
            s = used | opt
            value = 1
            for i in range(n):
                if s >> i & 1:
                    value *= w[i][idx[i]]
            total[s] += value
            if all(t & (t-1) == 0 for t in idx):
                matching[s] += value
            if not opt:
                break
            opt = (opt-1) & free
    for s in range(1 << n):
        v = [i for i in range(n) if s >> i & 1]
        joint = sum(c for t, c in enumerate(freq) if (t & s) == s)
        assert total[s]*L == joint*k**len(v)
        assert matching[s] == match(v)
    return L, len(freq), sum(a < 0 for a in cov.values()) // 2


if __name__ == "__main__":
    cases = [check(n, f) for n, f in product(range(2, 7), ["degree", "mixed"])]
    print("states, subsets, negative pairs", tuple(map(sum, zip(*cases))))
