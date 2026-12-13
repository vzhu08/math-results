"""Reference implementation of the slow-degree regular alignment algorithm.

Vertices are 0,...,n-1. Supply two sequences of neighbor sets. A trial
may fail. The outer routine always includes the identity candidate.
"""
from collections import deque
from itertools import zip_longest
from random import SystemRandom


class TrialFailure(Exception):
    pass


def choose(items, count, rng, n):
    """Uniform ordered sample. Abort the trial on exhausting a bit cap."""
    items = sorted(items)
    if len(items) < count:
        raise TrialFailure()
    result = []
    for _ in range(count):
        for _ in range(n):
            i = rng.getrandbits(max(1, (len(items) - 1).bit_length()))
            if i < len(items):
                result.append(items.pop(i))
                break
        else:
            raise TrialFailure()
    return result


def partition(g, k, rng):
    n, d = len(g), len(g[0])
    u = n // k
    if u < 3:
        raise TrialFailure()
    blocks = [list(range(j, n, u)) for j in range(u)]
    pairs = [choose(block, 2, rng, n) for block in blocks]
    for step in range(n * n + 1):
        a, b = ({p[j] for p in pairs} for j in (0, 1))
        bad = next((i for i in range(n)
                    if 4 * k * min(len(g[i] & a), len(g[i] & b)) < d), None)
        if bad is None:
            return a, b
        if step == n * n:
            break
        for j in sorted({v % u for v in g[bad]}):
            pairs[j] = choose(blocks[j], 2, rng, n)
    raise TrialFailure()


def connect(r, g, vertices):
    """Add edges of the induced graph until the sparse graph is connected."""
    seen = {min(vertices)}
    pending = list(seen)
    while len(seen) < len(vertices):
        while pending:
            v = pending.pop()
            for w in r[v] - seen:
                seen.add(w)
                pending.append(w)
        if seen == vertices:
            return
        edge = next(((v, min((g[v] & vertices) - seen)) for v in sorted(seen)
                     if (g[v] & vertices) - seen), None)
        if edge is None:
            raise TrialFailure()
        x, y = edge
        r[x].add(y)
        r[y].add(x)
        seen.add(y)
        pending.append(y)


def rotate(r, path):
    """One representative path for each discovered last vertex."""
    records = {path[-1]: path}
    pending = deque([path[-1]])
    inside = set(path)
    while pending:
        v = pending.popleft()
        p = records[v]
        for w in sorted(r[v]):
            if w not in inside:
                return "longer", p + [w]
            if w == p[0]:
                return "cycle", p
            i = p.index(w)
            other = p[i + 1]
            if other not in records:
                records[other] = p[:i + 1] + p[:i:-1]
                pending.append(other)
    return "records", records


def stage(r, g, path):
    kind, first = rotate(r, path)
    if kind != "records":
        return kind, first
    possible = {}
    for x, witness in first.items():
        kind, second = rotate(r, witness[::-1])
        if kind != "records":
            return kind, second
        for y, closing in second.items():
            possible[x, y] = closing
    for (x, y), closing in possible.items():
        if y in g[x]:
            r[x].add(y)
            r[y].add(x)
            return "cycle", closing
    raise TrialFailure()


def hamilton(g, vertices, rng):
    """Only read edges within vertices. Return a cyclic order or fail."""
    if len(vertices) < 3:
        raise TrialFailure()
    r = {x: set() for x in sorted(vertices)}
    for x in r:
        allowed = vertices & g[x]
        for y in choose(allowed, min(32, len(allowed)), rng, len(g)):
            r[x].add(y)
            r[y].add(x)
    connect(r, g, vertices)
    mid = next(x for x in r if len(r[x]) >= 2)
    x, y = sorted(r[mid])[:2]
    path = [x, mid, y]
    while True:
        kind, p = stage(r, g, path)
        if kind == "longer":
            path = p
            continue
        if len(p) == len(vertices):
            return p
        outside = vertices - set(p)
        i = next(i for i, v in enumerate(p) if r[v] & outside)
        path = [min(r[p[i]] & outside)] + p[i:] + p[:i]


def paths(g, cycle, fresh, t):
    """Yield paths oriented by the order of their anchor positions."""
    positions = {x: i for i, x in enumerate(cycle)}
    for i, x in enumerate(cycle):
        stack = [[x]]
        while stack:
            p = stack.pop()
            if len(p) == t + 1:
                for y in sorted(g[p[-1]] & positions.keys()):
                    if positions[y] > i:
                        yield (i, positions[y]), p[1:]
            else:
                for y in sorted((g[p[-1]] & fresh) - set(p), reverse=True):
                    stack.append(p + [y])


def common_path(g, h, c, e, left, right, t):
    tables = [{}, {}]
    streams = paths(g, c, left, t), paths(h, e, right, t)
    for step in zip_longest(*streams):
        for side, item in enumerate(step):
            if item is None:
                continue
            pair, interior = item
            tables[side].setdefault(pair, interior)
            if pair in tables[1 - side]:
                return tables[0][pair], tables[1][pair]
    raise TrialFailure()


def overlap(g, h, perm):
    return sum(perm[y] in h[perm[x]] for x in range(len(g))
               for y in g[x] if y > x)


def trial(g, h, k, rng):
    n, d = len(g), len(g[0])
    if d < 3 or k < 10:
        raise TrialFailure()
    t, target = 1, n ** (k + 2)
    while t <= n and d ** (2 * k * t) < target:
        t += 1
    if t > n:
        raise TrialFailure()
    a, b = partition(g, k, rng)
    f, j = partition(h, k, rng)
    c, e = hamilton(g, a, rng), hamilton(h, f, rng)
    image = dict(zip(c, e))
    left, right = set(range(n)) - a - b, set(range(n)) - f - j
    count = 0
    while k * len(left) >= n:
        u, v = common_path(g, h, c, e, left, right, t)
        image.update(zip(u, v))
        left.difference_update(u)
        right.difference_update(v)
        count += 1
    image.update(zip(hamilton(g, left | b, rng), hamilton(h, right | j, rng)))
    return [image[i] for i in range(n)], count


def align_regular(graph, other, rng=None):
    """Return a permutation list and its overlap, for simple regular inputs."""
    g, h = [[set(row) for row in source] for source in (graph, other)]
    n = len(g)
    if n < 1 or len(h) != n:
        raise ValueError("Expected two graphs of the same positive order")
    d = len(g[0])
    for source in (g, h):
        for x, row in enumerate(source):
            if (len(row) != d or x in row or
                    any(y not in range(n) or x not in source[y] for y in row)):
                raise ValueError("Expected simple undirected graphs of one degree")
    rng = SystemRandom() if rng is None else rng
    best = list(range(n))
    score = overlap(g, h, best)
    for k in range(10, n.bit_length()):
        try:
            p, _ = trial(g, h, k, rng)
        except TrialFailure:
            continue
        z = overlap(g, h, p)
        if z > score:
            best, score = p, z
    return best, score


def align_sparse_regular(graph, other, rng=None):
    """Run both regular and general sparse algorithms and keep the best."""
    from match import align

    g, h = [[set(row) for row in source] for source in (graph, other)]
    p, z = align_regular(g, h, rng)
    n = len(g)

    def matrix(source):
        return [bytearray(y in row for y in range(n)) for row in source]

    q = align(matrix(g), matrix(h))
    w = overlap(g, h, q)
    return (q, w) if w > z else (p, z)
