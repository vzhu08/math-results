"""Test the sharp leaf inequality using integer Laplacian determinants."""

from collections import Counter


def attach(tree, parent):
    return [s + [len(tree)] if i == parent else s for i, s in enumerate(tree)] + [[parent]]


def canonical(tree):
    def shape(v, p):
        return tuple(sorted(shape(w, v) for w in tree[v] if w != p))

    return min(shape(v, -1) for v in range(len(tree)))


def grow(trees):
    result = {}
    for tree in trees:
        for v in range(len(tree)):
            t = attach(tree, v)
            result[canonical(t)] = t
    return result.values()


def det(tree, a, b):
    # Bareiss elimination on bI+aL. All leading principal minors are positive.
    n = len(tree)
    m = [[0] * n for _ in tree]
    for i, neighbors in enumerate(tree):
        m[i][i] = b + a * len(neighbors)
        for j in neighbors:
            m[i][j] = -a
    prev = 1
    for k in range(n-1):
        pivot = m[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                m[i][j], rem = divmod(pivot*m[i][j] - m[i][k]*m[k][j], prev)
                assert rem == 0
        prev = pivot
    return m[-1][-1]


def check():
    trees = [[[]]]
    counts = Counter()
    for n, expected in enumerate([1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301], 2):
        trees = grow(trees)
        assert len(trees) == expected, (n, len(trees))
        if n < 4:
            continue
        path, star = [[]], [[]]
        for j in range(1, n):
            star = attach(star, 0)
            if j < n-1:
                path = attach(path, j-1)
        broom = attach(path, 1)
        path = attach(path, n-2)
        equality = {canonical(path), canonical(broom)}
        for a, b in [(1, 10), (1, 1), (7, 3), (10, 1)]:
            p, d, s = [det(t, a, b) for t in (path, broom, star)]
            assert p > d >= s
            for t in trees:
                extra = sum(len(row) == 1 for row in t) - 2
                z = det(t, a, b)
                assert z >= s and (z == s) == (canonical(t) == canonical(star))
                diff = p * d**extra - z * p**extra
                assert diff >= 0 and (diff == 0) == (canonical(t) in equality)
                counts[n] += 1
    print(sum(counts.values()), "integer comparisons on", sum(counts.values())//4, "trees")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()
