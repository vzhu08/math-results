"""Small exact census for the edge and endpoint polynomial decks (Python 3)."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import chain, permutations, product
from math import factorial


def canonical(n, edges):
    """Minimum edge list among orders with sorted degrees, and automorphism count."""
    deg = Counter(chain.from_iterable(edges))
    groups = defaultdict(list)
    for i in range(n):
        groups[deg[i]].append(i)
    best = None
    count = 0
    for parts in product(*(permutations(groups[d]) for d in sorted(groups))):
        ranks = {v: i for i, v in enumerate(chain.from_iterable(parts))}
        image = tuple(sorted((min(ranks[i], ranks[j]), max(ranks[i], ranks[j]))
                             for i, j in edges))
        if best is None or image < best:
            best, count = image, 1
        elif image == best:
            count += 1
    return best, count


def graphs(limit):
    level = {(): 1}
    for n in range(1, limit + 1):
        previous, level = level, {}
        for edges in previous:
            for mask in range(1 << (n - 1)):
                new = tuple((i, n-1) for i in range(n-1) if mask >> i & 1)
                key, order = canonical(n, edges + new)
                level[key] = order
        assert sum(factorial(n) // a for a in level.values()) == 2 ** (n*(n-1)//2)
        yield n, level


@lru_cache(None)
def polynomial(vertices, edges):
    """Descending coefficients by traces of powers and Newton identities."""
    neighbors = {v: [] for v in vertices}
    for i, j in edges:
        if i in neighbors and j in neighbors:
            neighbors[i].append(j)
            neighbors[j].append(i)
    rows = {v: [int(v == w) for w in vertices] for v in vertices}
    traces = [0]
    coeffs = [1]
    for k in range(1, len(vertices) + 1):
        rows = {v: [sum(rows[w][j] for w in neighbors[v]) for j in range(len(vertices))]
                for v in vertices}
        traces.append(sum(rows[v][j] for j, v in enumerate(vertices)))
        value = -sum(coeffs[k-j] * traces[j] for j in range(1, k+1))
        assert value % k == 0
        coeffs.append(value // k)
    return tuple(coeffs)


def cards(n, edges):
    vertices = tuple(range(n))
    edge, pin = [], []
    for e in edges:
        edge.append(polynomial(vertices, tuple(f for f in edges if f != e)))
        pin.append(polynomial(tuple(v for v in vertices if v not in e), edges))
    return tuple(sorted(edge)), tuple(sorted(pin))


def active_components(edges):
    parts = []
    for u, v in edges:
        hit = [p for p in parts if u in p or v in p]
        parts = [p for p in parts if p not in hit] + [set.union({u, v}, *hit)]
    return parts


def one_component_constant(n, edge, pin):
    sums = [n + 1 + (p[2] if len(p) >= 3 else 0) for p in pin]
    if n % 2:
        if sum(sums) == 4*n:
            return -2
        return next((p[-1] for p in edge if p[-1]), 0)
    marked = [s for s, p in zip(sums, pin) if p[-1] % 2]
    k = len(marked)
    if not k:
        return 0
    if 2*k == n and sum(marked) == 2*n:
        return (-1)**(n//2)
    assert k % 2 == 0
    return 2*(-1)**(n//2) - 2*(-1)**((n-k)//2)


def shortest_cycle(n, edges):
    """Independent check by shortest paths after removing a single edge."""
    best = None
    for omitted in edges:
        s, t = omitted
        distance = {s: 0}
        queue = [s]
        for v in queue:
            for e in edges:
                if v not in e or e == omitted:
                    continue
                u = sum(e) - v
                if u not in distance:
                    distance[u] = distance[v] + 1
                    queue.append(u)
        if t in distance:
            best = min(best or n+1, distance[t] + 1)
    return best


def check_coefficients(n, edges, edge, pin, p):
    m = len(edges)
    girth = shortest_cycle(n, edges)
    detected = None
    for j in range(n+1):
        b = sum(q[j-2] for q in pin if j >= 2)
        observed = b + sum(q[j] for q in edge)
        assert observed == (m-j)*p[j]
        if j < m and j*p[j] + 2*b and detected is None:
            detected = j
            assert j*p[j] + 2*b < 0
        if j == m and girth is None:
            assert j*p[j] + 2*b == 0
    assert detected == (girth if girth is not None and girth < m else None)
    if detected and n > m and len(active_components(edges)) == 1:
        assert all(not any(q[m-n:]) for q in edge + pin)
        reduced_edge = [q[:m+1] for q in edge]
        reduced_pin = [q[:m-1] for q in pin]
        assert all(len(q) == m+1 for q in reduced_edge)
        assert all(len(q) == m-1 for q in reduced_pin)
        assert one_component_constant(m, reduced_edge, reduced_pin) == p[m]


def main():
    for n, level in graphs(7):
        seen = defaultdict(set)
        single = total = 0
        for edges in level:
            if not edges:
                continue
            p = polynomial(tuple(range(n)), edges)
            edge, pin = cards(n, edges)
            check_coefficients(n, edges, edge, pin, p)
            seen[edge, pin].add(p)
            if len(edges) == n:
                total += 1
                if len(active_components(edges)) == 1:
                    single += 1
                    assert one_component_constant(n, edge, pin) == p[-1]
        collisions = [group for group in seen.values() if len(group) > 1]
        if n >= 4:
            assert collisions == [{(1, 0, -3, z) + (0,)*(n-3) for z in (0, -2)}]
        else:
            assert not collisions
        print(n, len(level)-1, total, single, len(collisions))


if __name__ == "__main__":
    main()
