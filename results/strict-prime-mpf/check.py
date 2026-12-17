"""Exact component tests for the strict primality reduction, Python 3.7+."""
from collections import Counter
from itertools import combinations


def connect(g, a, b):
    assert a != b and b not in g[a]
    g[a].add(b)
    g[b].add(a)


def square_free(g):
    seen = set()
    for row in g.values():
        for a, b in combinations(row, 2):
            pair = frozenset((a, b))
            assert pair not in seen
            seen.add(pair)


def filler():
    # Nonvertical lines are indexed by slope and intercept.
    g = {(k, x, y): set() for k in range(2) for x in range(13) for y in range(13)}
    for m in range(13):
        for b in range(13):
            for x in range(13):
                connect(g, (0, x, (m*x+b) % 13), (1, m, b))
    lines = sorted(g.pop((0, 0, 0)))
    for line in lines:
        g[line].remove((0, 0, 0))
    for j in range(1, 13, 2):
        connect(g, lines[j], lines[j+1])
    assert len(g) == 337
    assert all(len(row) == 13 - (u == lines[0]) for u, row in g.items())
    square_free(g)
    reached = {lines[0]}
    while True:
        more = reached.union(*(g[v] for v in reached))
        if reached == more:
            break
        reached = more
    assert reached == set(g)
    return g, lines[0]


def blocks(m, n, i, j):
    """Return the entries of the edge block of A and of T."""
    if m > n:
        return blocks(n, m, j, i)
    if m == n:
        return m == 2 or (i-j) % m in (1, m-1), i == j
    if m == 3 and n == 12:
        return i != j % 3, i == j % 3
    assert (m, n) == (2, 12)
    return True, i == (j//2) % 2


def product(h, k, a):
    for u in h:
        # A set equality alone would overlook entries greater than one.
        counts = Counter(w for v in h[u] for w in k[v])
        assert counts == Counter(a[u])


def check(xsize, n):
    # Use one complete filler on each original vertex and the hub.
    # This tests the lifts, without the full prime-degree padding.
    sides = ((3, xsize), (2, n))
    sizes = {'hub': 12}
    perm = {'hub': 'hub'}
    for m, length in sides:
        for i in range(length):
            for role in ('vertex', 'port'):
                u = m, i, role
                sizes[u] = m
                perm[u] = (m, (i+length//2) % length, role) if length % 2 == 0 else u
    base = {u: set() for u in sizes}
    for m, length in sides:
        for i in range(length):
            u = m, i, 'vertex'
            v = m, i, 'port'
            connect(base, u, (m, (i+1) % length, 'vertex'))
            connect(base, u, v)
            connect(base, v, 'hub')
    f, r = filler()
    for u in list(base):
        if u != 'hub' and u[-1] != 'vertex':
            continue
        for w in f:
            sizes[u, w] = sizes[u]
            perm[u, w] = perm[u], w
            base[u, w] = {(u, v) for v in f[w]}
        connect(base, u, (u, r))
    square_free(base)
    a = {(u, i): set() for u in sizes for i in range(sizes[u])}
    t = {x: set() for x in a}
    d = {x: set() for x in a}
    for (u, i) in a:
        m = sizes[u]
        d[u, i] = {(u, j) for j in range(m) if blocks(m, m, i, j)[0]}
        for v in base[u]:
            for j in range(sizes[v]):
                edge, link = blocks(m, sizes[v], i, j)
                if edge:
                    a[u, i].add((v, j))
                if link:
                    t[u, i].add((v, j))
    product(d, t, a)
    product(t, d, a)
    assert all(len(a[x]) % 2 == 0 for x in a)

    def simple(h):
        for x in h:
            assert x not in h[x] and all(x in h[y] for y in h[x])

    simple(a)
    if xsize == 6:
        flip = {(u, i): ((perm[u], i) if sizes[u] == 3 else
                         (u, (i+sizes[u]//2) % sizes[u])) for u, i in a}
        h = {x: {flip[x]} for x in a}
        k = {x: a[flip[x]] for x in a}
        simple(h)
        simple(k)
        product(h, k, a)
    if n == 6:
        q = {u: perm[u] if sizes[u] == 2 else u for u in base}
        h = {(u, i): d[q[u], i] for u, i in a}
        k = {(u, i): t[q[u], i] for u, i in a}
        simple(h)
        simple(k)
        product(h, k, a)
        assert all(len(h[x]) == 2 and len(k[x]) > 1 for x in a)
    print("Cycle lengths", xsize, n, "vertices in test lift", len(a), "products checked")


if __name__ == "__main__":
    for x in (5, 6):
        for y in (5, 6):
            check(x, y)
