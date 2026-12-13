"""Checks for forest.py. Run without -O from this directory."""
import itertools as it
import random
from collections import Counter

from forest import forest_match, parameters, profile, reserve, trimmed


def matrix(n, bits):
    x = [bytearray(n) for i in range(n)]
    for (i, j), a in zip(it.combinations(range(n), 2), bits):
        x[i][j] = x[j][i] = a
    return x


def check_reservoirs():
    for n in range(1, 82):
        mod = n if n % 2 else n+1
        for m in {0, n//8, parameters(n)[0], n//2}:
            owner = {}
            for i in range(n):
                seen = set()
                for j in range(1, m+1):
                    a, b = sorted(((i-j) % mod, (i+j) % mod))
                    if b == n:
                        continue
                    assert a < b and (a, b) not in owner
                    assert a not in seen and b not in seen
                    owner[a, b] = i
                    seen.update((a, b))
                assert len(seen) in {2*m, 2*m-2}
            for a, b in it.combinations(range(n), 2):
                assert reserve(n, a, b, m) == owner.get((a, b), -1)


def reference_trim(X, m, cutoff):
    """Reconstruct reserves by owner and test connectivity by search."""
    n = len(X)
    mod = n if n % 2 else n+1
    blocked = set()
    reserved = set()
    for v in range(n):
        for k in range(1, m+1):
            u, w = sorted(((v-k) % mod, (v+k) % mod))
            if w < n:
                reserved.add((u, w))
                if X[u][w]:
                    blocked.add(v)
    forest = [set() for _ in range(n)]
    for u, w in it.combinations(range(n), 2):
        if (u, w) in reserved or not X[u][w]:
            continue
        seen, stack = {u}, [u]
        while stack and w not in seen:
            z = stack.pop()
            for j in forest[z]-seen:
                seen.add(j)
                stack.append(j)
        if w not in seen:
            forest[u].add(w)
            forest[w].add(u)
    blocked.update(i for i, row in enumerate(forest) if len(row) > cutoff)
    return [set() if i in blocked else row-blocked for i, row in enumerate(forest)]


def decode(code, vertices):
    stack = []
    index = 0
    for symbol in code:
        if symbol == '(':
            v = vertices[index]
            if index:
                yield stack[-1], v
            stack.append(v)
            index += 1
        else:
            assert symbol == ')'
            stack.pop()
    assert index == len(vertices) and not stack


def check_pair(x, y, params):
    n = len(x)
    order, gain = forest_match(x, y, params)
    assert sorted(order) == list(range(n))
    m, cap, d = params or parameters(n)
    profiles = []
    for z in (x, y):
        trees = profile(z, params)
        base = trimmed(z, m, d)
        expected = reference_trim(z, m, d)
        assert all(sorted(row) == sorted(truth) for row, truth in zip(base, expected))
        assert sorted(v for _, vs in trees for v in vs) == list(range(n))
        for code, vs in trees:
            assert len(vs) <= cap
            edges = list(decode(code, vs))
            assert len(edges) == len(vs)-1
            assert all(z[u][v] and v in base[u] for u, v in edges)
        cut = sum(map(len, base))//2 - (n-len(trees))
        assert 0 <= cut <= n//(1+(cap-1)//d)
        profiles.append(Counter(w for w, _ in trees))
    common = profiles[0] & profiles[1]
    assert gain == sum((len(w)//2-1)*count for w, count in common.items())
    assert gain <= sum(x[u][v] and y[order[u]][order[v]]
                       for u, v in it.combinations(range(n), 2))
    return gain


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    check_reservoirs()
    pairs = 0
    for n in range(1, 5):
        graphs = [matrix(n, bits) for bits in it.product([0, 1], repeat=n*(n-1)//2)]
        for x, y in it.product(graphs, repeat=2):
            check_pair(x, y, None)
            pairs += 1
    print("Reservoir orders 1 to 81, ordered graph pairs", pairs)
    rng = random.Random(487253)
    for i in range(400):
        n = rng.randrange(8, 110)
        p = (0., 1/n, 3/n, 0.25, 0.85, 1.)[i % 6]
        x, y = [matrix(n, (rng.random() < p for _ in range(n*n))) for _ in range(2)]
        params = (rng.randrange(n//8+1), rng.randrange(2, 35), rng.randrange(2, 10))
        check_pair(x, y, params)
        assert check_pair(x, x, params) == n-len(profile(x, params))
    path = [bytearray(1500) for _ in range(1500)]
    for i in range(1499):
        path[i][i+1] = path[i+1][i] = 1
    assert check_pair(path, path, (0, 19, 2)) == 1350
    print("400 seeded pairs and their self-matches, 1500-vertex path passed")
