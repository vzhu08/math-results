"""Construct and check the prescribed-factor reduction with integer arithmetic.

A graph is a list of neighbor sets on consecutive vertices starting at zero.
The first block contains one vertex for each layer-labelled block of tokens.
The second block contains tokens, followed by the d markers and d colors.
No external packages are needed.
"""

from itertools import combinations, product


def instance(edges, d=3, colors=None, joined=True):
    """Return B, A, and (when a coloring is supplied) the matching witness C.

    Input edges are distinct pairs of integers written smaller endpoint first.
    Colors, if given, are indexed by the input vertices. Isolates are ignored.
    The default target is one biclique. Set joined=False for the two components.
    """
    edges = list(edges)
    if (not edges or d < 3 or len(set(edges)) != len(edges)
            or any(u >= v for u, v in edges)):
        raise ValueError("Use a nonempty simple graph and d >= 3")
    layers = [[] for _ in range(d)]
    ports = {}
    labels = []

    def fresh(c=None):
        labels.append(c)
        return len(labels) - 1

    def spare(used):
        return [fresh(c) for c in range(d) if c not in used]

    for u, v in edges:
        a, b = (0, 1) if colors is None else (colors[u], colors[v])
        if a == b or a not in range(d) or b not in range(d):
            raise ValueError("The supplied coloring is not proper")
        i, j = fresh(a), fresh(b)
        ports.setdefault(u, []).append(i)
        ports.setdefault(v, []).append(j)
        layers[0].append([i, j] + spare({a, b}))

    for cycle in ports.values():
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            tail = spare({labels[a]})
            layers[1].append([a] + tail)
            layers[2].append([b] + tail)

    m = len(labels)
    n = d * m
    blocks = []
    for ell, layer in enumerate(layers):
        used = set()
        for block in layer:
            assert len(set(block)) == d and used.isdisjoint(block)
            used.update(block)
            for t in range(d):
                blocks.append((ell, [d * i + t for i in block]))
        for i in range(m):
            if i not in used:
                blocks.append((ell, [d * i + t for t in range(d)]))
    assert len(blocks) == n

    def empty():
        return [set() for _ in range(2 * (n + d))]

    def link(graph, i, j):
        graph[i].add(j)
        graph[j].add(i)

    B, A, C = empty(), empty(), empty()
    for x, (ell, block) in enumerate(blocks):
        for y in block:
            link(B, x, n + y)
        link(C, x, 2 * n + ell)
        if joined:
            link(C, x, 2 * n + d + ell)
    for k in range(d):
        w, l = 2 * n + k, 2 * n + d + k
        for i in range(d):
            link(B, w, 2 * n + d + i)
        for i in range(n):
            link(A, i, l)
            link(A, n + i, w)
            if joined:
                link(A, i, w)
                link(A, n + i, l)
    assert all(len(row) == d for row in B)
    if colors is None:
        return B, A, None
    for i, c in enumerate(labels):
        for t in range(d):
            label = (c + t) % d
            link(C, n + d * i + t, 2 * n + d + label)
            if joined:
                link(C, n + d * i + t, 2 * n + label)
    return B, A, C


def check_product(B, A, C):
    """Check every nonzero contribution, including forbidden extra walks."""
    for G in (B, A, C):
        assert len(G) == len(A)
        assert all(i not in r and all(i in G[j] for j in r)
                   for i, r in enumerate(G))
    for row, expected in zip(B, A):
        actual = set()
        for k in row:
            assert actual.isdisjoint(C[k]), "entry of BC exceeds one"
            actual.update(C[k])
        assert actual == expected


def clique_obstruction(B, d):
    """Certify infeasibility from the matrix alone.

    Two neighborhoods sharing d-1 tokens force the others to agree.
    After identifying them, a clique on d+1 classes precludes a coloring.
    Failure to find such a clique is inconclusive on general inputs.
    """
    n = len(B) // 2 - d
    parent = list(range(len(B)))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    previous = {}
    for row in B[:n]:
        assert len(row) == d
        for v in row:
            u = previous.setdefault(frozenset(row - {v}), v)
            parent[root(v)] = root(u)

    neighbors = {}
    for row in B[:n]:
        for u, v in combinations(row, 2):
            i, j = root(u), root(v)
            if i == j:
                return True
            neighbors.setdefault(i, set()).add(j)
            neighbors.setdefault(j, set()).add(i)

    def contains(candidates, size):
        if not size:
            return True
        while len(candidates) >= size:
            v = candidates.pop()
            if contains(candidates & neighbors[v], size - 1):
                return True
        return False

    return contains(set(neighbors), d + 1)


def self_test():
    cases = positives = entries = 0
    for d in (3, 4, 5):
        pairs = list(combinations(range(4), 2))
        for mask in range(1, 1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
            witness = next((c for c in product(range(d), repeat=4)
                            if all(c[u] != c[v] for u, v in edges)), None)
            B, A, _ = instance(edges, d)
            if witness is not None:
                B2, A2, C = instance(edges, d, witness)
                assert (B, A) == (B2, A2)
                check_product(B, A, C)
                split_B, split_A, split_C = instance(edges, d, witness, joined=False)
                assert split_B == B
                check_product(split_B, split_A, split_C)
                positives += 1
                entries += 2 * len(A) ** 2
            else:
                assert clique_obstruction(B, d)
            cases += 1
        if d > 3:
            B, _, _ = instance(combinations(range(d + 1), 2), d)
            assert clique_obstruction(B, d)
            cases += 1
    print(f"{cases} cases, {positives} colorable, {entries} product entries checked")


if __name__ == "__main__":
    self_test()
