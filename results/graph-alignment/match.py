"""Reference sparse graph alignment. Vertices are 0,...,n-1. See ALGORITHM.md."""


def overlap(X, Y, order):
    return sum(1 for i, a in enumerate(order) for j in range(i)
               if X[i][j] and Y[a][order[j]])


def complete(n, pairs):
    order = [-1] * n
    used = bytearray(n)
    for a, b in pairs:
        assert 0 <= a < n and 0 <= b < n and order[a] == -1 and not used[b]
        order[a] = b
        used[b] = 1
    free = (i for i, flag in enumerate(used) if not flag)
    return [a if a >= 0 else next(free) for a in order]


def paths(X, t):
    """Pack ordinary paths across t equal layers by maximal matchings."""
    w = len(X) // t
    child = [-1] * len(X)
    for i in range(t - 1):
        used = bytearray(w)
        for a in range(i * w, (i + 1) * w):
            for j in range(w):
                b = (i + 1) * w + j
                if X[a][b] and not used[j]:
                    child[a] = b
                    used[j] = 1
                    break
    for a in range(w):
        path = [a]
        while child[path[-1]] != -1:
            path.append(child[path[-1]])
        if len(path) == t:
            yield path


def neighbors(X, a, start, w):
    return [i for i in range(w) if X[a][start + i]]


def stars(X, Y, m, budget):
    """Match fresh pairs by decreasing common-anchor count. None means capped."""
    w = len(X) - m
    weights = [0] * (w * w)
    for a in range(m):
        left = neighbors(X, a, m, w)
        right = neighbors(Y, a, m, w)
        budget -= len(left) * len(right)
        if budget < 0:
            return None
        for u in left:
            for v in right:
                weights[u * w + v] += 1
    buckets = [[] for _ in range(m + 1)]
    for node, weight in enumerate(weights):
        buckets[weight].append(node)
    pairs = [(a, a) for a in range(m)]
    seen, taken = bytearray(w), bytearray(w)
    for bucket in reversed(buckets):
        for node in bucket:
            u, v = divmod(node, w)
            if not seen[u] and not taken[v]:
                seen[u] = taken[v] = 1
                pairs.append((m + u, m + v))
    return pairs


def anchored(X, Y, m, counts, budget, observe=None):
    """Return packed pairs including anchors, or None if skipped or capped."""
    n, t, total = len(X), len(counts), sum(counts)
    w = (n - m) // t
    if not w or total > m or not total:
        return None
    stride = w * w
    size = t * stride
    live = bytearray(size)
    parents = [[] for _ in range(size)]
    children = [[] for _ in range(size)]
    degree = [0] * size
    pool = 0
    for i, count in enumerate(counts):
        start = m + i * w
        possible = bytearray([1]) * stride
        for _ in range(count):
            hit = bytearray(stride)
            for a in range(pool * m // total, (pool + 1) * m // total):
                left = neighbors(X, a, start, w)
                right = neighbors(Y, a, start, w)
                budget -= len(left) * len(right)
                if budget < 0:
                    return None
                for u in left:
                    for v in right:
                        hit[u * w + v] = 1
            for j in range(stride):
                possible[j] &= hit[j]
            pool += 1
        if i == 0:
            live[:stride] = possible
            continue
        first = i * stride
        left = [neighbors(X, a, start, w) for a in range(start - w, start)]
        right = [neighbors(Y, a, start, w) for a in range(start - w, start)]
        for prev in range(first - stride, first):
            if not live[prev]:
                continue
            u, v = divmod(prev % stride, w)
            if not left[u] or not right[v]:
                continue
            budget -= len(left[u]) * len(right[v])
            if budget < 0:
                return None
            for a in left[u]:
                for b in right[v]:
                    j = a * w + b
                    if possible[j]:
                        node = first + j
                        live[node] = 1
                        parents[node].append(prev)
                        children[prev].append(node)
                        degree[node] += 1

    pairs = [(a, a) for a in range(m)]
    cursor = size - stride
    queue = []

    def kill(node):
        if live[node]:
            live[node] = 0
            queue.append(node)

    while True:
        if observe is not None:
            observe(pairs, live)
        while cursor < size and not live[cursor]:
            cursor += 1
        if cursor == size:
            return pairs
        chain = [cursor]
        for _ in range(t - 1):
            chain.append(next(z for z in parents[chain[-1]] if live[z]))
        for i, node in enumerate(reversed(chain)):
            u, v = divmod(node % stride, w)
            pairs.append((m + i * w + u, m + i * w + v))
            for k in range(w):
                kill(i * stride + u * w + k)
                kill(i * stride + k * w + v)
        while queue:
            for nxt in children[queue.pop()]:
                if live[nxt]:
                    degree[nxt] -= 1
                    if not degree[nxt]:
                        kill(nxt)


def trials(X, Y):
    n = len(X)
    assert n == len(Y)
    yield list(range(n))
    H = (n - 1).bit_length()
    B = max(2, (H - 1).bit_length())
    for t in range(2, min(B, n) + 1):
        pairs = (item for a, b in zip(paths(X, t), paths(Y, t)) for item in zip(a, b))
        yield complete(n, pairs)
    for h in range(2, min(B, n) + 1):
        m = n // h
        pairs = stars(X, Y, m, n * n * H // (1 << h))
        if pairs is not None:
            yield complete(n, pairs)
        for t in range(2, min(B, n - m) + 1):
            for v in range(1, t + 1):
                for u in range(1, B * v + 1):
                    R = [(i * u + v - 1) // v for i in range(t + 1)]
                    counts = [b - a for a, b in zip(R, R[1:])]
                    pairs = anchored(X, Y, m, counts, n * n * B * B)
                    if pairs is not None:
                        yield complete(n, pairs)


def align(X, Y):
    """Return an order mapping vertices of X to vertices of Y."""
    return max(trials(X, Y), key=lambda order: overlap(X, Y, order))
