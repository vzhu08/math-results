"""Exact checks for subtree realization and indistinguishable trees. Python 3.7+."""

from functools import lru_cache
from itertools import zip_longest

# Coefficients are in ascending order. Each tuple of children denotes one root.


def plus(a, b, sign=1):
    c = [x + sign * y for x, y in zip_longest(a, b, fillvalue=0)]
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return tuple(c) if a and b else ()


def node(*children):
    return tuple(t for t in children if t is not None)


def path(n):
    t = None
    for _ in range(n):
        t = node(t)
    return t


def twins(j, i):
    r, a, m, b = map(path, (j, j+1, j+2, i))
    return node(a, node(a, node(m, r, b))), node(m, node(r, node(a, a, b)))


def graph(tree):
    adj = []

    def visit(t):
        v = len(adj)
        adj.append([])
        for branch in t:
            u = visit(branch)
            adj[u].append(v)
            adj[v].append(u)
        return v

    visit(tree)
    return adj


def counts(adj, root=0):
    """Partition subtrees by their vertex closest to the root."""
    def visit(v, parent):
        local, below = (0, 1), ()
        for u in adj[v]:
            if u != parent:
                child, total = visit(u, v)
                local = times(local, plus((1,), child))
                below = plus(below, total)
        return local, plus(below, local)

    return visit(root, -1)


def combine(pairs):
    """Join each list of branches in a binary tree, with identical new vertices."""
    if len(pairs) == 1:
        return pairs[0]
    split = len(pairs)//2
    left, right = combine(pairs[:split]), combine(pairs[split:])
    return tuple(node(a, b) for a, b in zip(left, right))


def power(n):
    """A pair with difference x^(n+3)."""
    def step(j, k):
        return combine([twins(j, k+1), twins(j, k)[::-1]])
    return combine([step(1, n)] + [step(0, n+i)[::-1] for i in range(4)])


def realize(coeffs):
    """Realize x^3 times the polynomial with the given coefficient list."""
    pairs = []
    for i, z in enumerate(coeffs):
        if z:
            pair = power(i)
            pairs.extend([pair if z > 0 else pair[::-1]] * abs(z))
    return combine(pairs) if pairs else ((), ())


def require(test, msg):
    if not test:
        raise AssertionError(msg)


def check_pair(coeffs):
    a, b = map(graph, realize(coeffs))
    require(len(a) == len(b), "order")
    require(max(map(len, a+b)) <= 4, "degree")
    ra, ua = counts(a)
    rb, ub = counts(b)
    require(ra == rb, "rooted counts")
    require(plus(ua, ub, -1) == plus((), (0, 0, 0) + coeffs), "subtree gap")
    return len(a)


def deck_pair(n):
    a, b = twins(0, 0)

    def host(l1, l2, r1, r2):
        t = node(r1, r2)
        for _ in range(n - 30):
            t = node(t)
        return graph(node(l1, l2, t))

    return host(a, a, b, b), host(a, b, a, b)


def canonical(adj):
    """Exact unrooted isomorphism invariant using all choices of root."""
    def code(v, parent):
        return "(" + "".join(sorted(code(u, v) for u in adj[v] if u != parent)) + ")"
    return min(code(v, -1) for v in range(len(adj)))


def deck(adj):
    @lru_cache(None)
    def branch(v, p):
        r = (0, 1)
        for u in adj[v]:
            if u != p:
                r = times(r, plus((1,), branch(u, v)))
        return r

    return sorted(branch(v, -1) for v in range(len(adj)))


def check_deck(n):
    a, b = deck_pair(n)
    require(len(a) == len(b) == n and max(map(len, a+b)) == 3, "tree sizes")
    require(canonical(a) != canonical(b), "isomorphism")
    require(counts(a)[1] == counts(b)[1], "global vector")
    require(deck(a) == deck(b), "local vectors")


def small_orders():
    """Generate each unordered rooted tree once, in nondecreasing branch order."""
    pool = []
    a, b = twins(0, 0)

    def forest(size, start):
        if size == 0:
            yield ()
            return
        for k in range(start, len(pool)):
            order, t = pool[k]
            if order > size:
                break
            for rest in forest(size-order, k):
                yield (t,) + rest

    def shape(t):
        return tuple(sorted(shape(c) for c in t))

    def avoids(t):
        return shape(t) != shape(a) and all(avoids(c) for c in t)

    def normalize(t):
        if shape(t) == shape(a):
            return b
        return tuple(normalize(c) for c in t)

    # Orders 1 and 2 are immediate. Orders 3 through 12 come from Bartha's 2019 Table 1.
    orders = [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]
    classes = [1, 1, 2, 4, 9, 20, 47, 112, 274, 679, 1717, 4393]
    for n, (expected, distinct) in enumerate(zip(orders, classes), 1):
        level = list(forest(n-1, 0))
        require(len(set(map(shape, level))) == len(level) == expected, "tree enumeration")
        vectors = set()
        for t in level:
            reduced = normalize(t)
            v = counts(graph(t))[0]
            require(avoids(reduced) and counts(graph(reduced))[0] == v, "normalization")
            vectors.add(v)
        require(len(vectors) == distinct, "class count")
        pool.extend((n, t) for t in level)


def composition_check():
    # K2[P3], numbered 0..2 in one fiber and 3..5 in the other.
    def connected(mask):
        seen = mask & -mask
        while True:
            more = seen
            for i in range(6):
                if seen >> i & 1:
                    for j in range(6):
                        if i//3 != j//3 or abs(i-j) == 1:
                            more |= mask & (1 << j)
            if more == seen:
                return seen == mask
            seen = more

    require(sum(connected(s) for s in range(1, 64)) == 61, "product")
    require(64 - (8-6)**2 == 60, "composition")


if __name__ == "__main__":
    composition_check()
    small_orders()
    print("Verified rooted tree and equivalence class counts through order 12.")
    for j in range(2):
        for i in range(16):
            t, u = map(graph, twins(j, i))
            require(len(t) == len(u) == 7 + 4*j + i, "twin orders")
            require(counts(t)[0] == counts(u)[0], "root counts")
    for n in range(30, 51):
        check_deck(n)
    for coeffs in [(), (1,), (0, 0, -1), (-1, 1), (-2, 7, -7, 2)]:
        print("Q =", coeffs, "vertices per tree =", check_pair(coeffs))
    print("Checked 32 rooted pairs, both decks for orders 30 through 50, and K2[P3].")
