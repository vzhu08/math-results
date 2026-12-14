"""Exact checks of the marked-circuit identities in README.md (Python 3.7+)."""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def pairings(stubs):
    if not stubs:
        yield {}
    else:
        x = stubs[0]
        for j, y in enumerate(stubs[1:], 1):
            for p in pairings(stubs[1:j] + stubs[j + 1:]):
                p[x], p[y] = y, x
                yield p


def choices(g, vertices):
    pools = [pairings([i for i, v in enumerate(g) if v == u]) for u in vertices]
    for parts in product(*pools):
        yield {x: y for p in parts for x, y in p.items()}


def smooth(g, pairs):
    # Edge endpoints occupy consecutive slots 2i and 2i+1.
    seen, free, circuits = set(), [], []
    for x in sorted(range(len(g)), key=lambda i: i in pairs):
        if x // 2 in seen:
            continue
        y, visits = x, []
        while y // 2 not in seen:
            seen.add(y // 2)
            visits.append(g[y])
            if y ^ 1 not in pairs:
                free.extend((x, y ^ 1))
                break
            y = pairs[y ^ 1]
        else:
            assert y == x
            circuits.append(visits)
    return free, circuits


def check_graph(g):
    vertices = sorted(set(g))
    assert set(Counter(g).values()) == {4}
    n = len(vertices)
    euler = sum(all(deg[v] == 2 for v in vertices) for deg in
                (Counter(g[2*i + c] for i, c in enumerate(bits))
                 for bits in product(range(2), repeat=2*n)))
    assert euler * 2**n == sum(2**len(smooth(g, p)[1]) for p in choices(g, vertices))
    checked = 0
    for kept in subsets(vertices):
        t = len(kept)
        for outside in choices(g, set(vertices) - set(kept)):
            free, done = smooth(g, outside)
            edges = [(g[free[i]], g[free[i+1]]) for i in range(0, len(free), 2)]
            # P_t from degree-2 edge subsets in the compressed graph.
            right = Counter()
            for subset in subsets(edges):
                if any(c != 2 for c in Counter(v for e in subset for v in e).values()):
                    continue
                components = []
                for e in subset:
                    block = set(e)
                    for old in components.copy():
                        if old & block:
                            components.remove(old)
                            block.update(old)
                    components.append(block)
                j = len(components)
                length = max(map(len, components), default=0)
                for extra in subsets(done):
                    right[j + len(extra), j, length] += 3**(t - len(subset))
            # Direct marking in the original graph. Compare all caps and powers of a.
            left = Counter()
            for inside in choices(g, kept):
                _, circuits = smooth(g, {**outside, **inside})
                for marks in subsets(circuits):
                    visits = [[v for v in c if v in kept] for c in marks]
                    flat = [v for trace in visits for v in trace]
                    if len(flat) == len(set(flat)):
                        left[len(marks), sum(bool(c) for c in visits),
                             max(map(len, visits), default=0)] += 1
            assert left == right, (g, kept, outside, left, right)
            checked += 1
    return checked


def check_ports(r):
    # Distinct external ends have negative labels. Check every local pairing
    # for the path and all relabellings for one induced matching.
    g = []
    for i in range(r - 2):
        g.extend((i, i+1))
    port = 0
    for i in range(r - 1):
        for _ in range(4 - g.count(i)):
            port += 1
            g.extend((-port, i))
    assert port == 2*r
    for p in choices(g, range(r - 1)):
        free, done = smooth(g, p)
        assert not done and sorted(g[x] for x in free) == list(range(-port, 0))
    orders = Counter()
    for perm in permutations(range(port)):
        labels = [perm[-g[x]-1] for x in free]
        orders[frozenset(frozenset(labels[i:i+2]) for i in range(0, port, 2))] += 1
    assert set(orders.values()) == {2**r * factorial(r)}
    return len(orders)


if __name__ == "__main__":
    graphs = [
        [0, 0]*2, [0, 1]*4, [0, 0, 0, 1, 0, 1, 1, 1], [0, 0]*2 + [1, 1]*2,
        [0, 1, 1, 2, 2, 0]*2, [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2],
        [0, 1, 1, 2, 2, 3, 3, 0]*2, [v for e in combinations(range(5), 2) for v in e]
    ]
    print("Conditional marking identities:", sum(map(check_graph, graphs)))
    print("Distinct port matchings:", [check_ports(r) for r in range(2, 5)])
