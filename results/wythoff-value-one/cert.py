"""Ordinary Wythoff Nim, Grundy value one. Python 3, standard library only.

Run this file to check the finite certificate, or call pair(n) and is_one(x, y).
Entries of TABLE are (first offset, difference offset, child 0, child 1).
165 denotes the missing second child. The table is the only proof input.
"""
from collections import deque

TABLE = (
    (0, 1, 0, 1), (0, -1, 2, 165), (0, 1, 3, 4), (-1, 1, 5, 6),
    (-2, -2, 7, 165), (1, 0, 8, 9), (0, 0, 10, 165), (0, 1, 11, 12),
    (-1, 1, 13, 14), (-2, -2, 15, 165), (-1, 0, 16, 17), (-1, 1, 18, 19),
    (-2, 1, 20, 165), (1, -2, 21, 22), (0, 0, 23, 165), (0, 1, 24, 25),
    (0, -1, 26, 19), (-1, 1, 27, 165), (-1, 1, 28, 29), (-1, 1, 5, 165),
    (0, -3, 30, 31), (0, 0, 32, 33), (-1, 1, 34, 165), (-1, 1, 35, 36),
    (-1, 1, 37, 38), (-2, -3, 39, 165), (0, 1, 40, 4), (-1, -2, 30, 31),
    (-1, 1, 41, 42), (-1, -1, 7, 165), (0, 0, 10, 43), (-1, 1, 44, 165),
    (-1, 1, 45, 46), (-1, 1, 47, 165), (-1, -3, 48, 49), (-1, 1, 50, 51),
    (0, -1, 52, 165), (1, 0, 53, 54), (0, 0, 55, 165), (0, 1, 56, 57),
    (-1, 1, 58, 6), (-1, 1, 59, 60), (0, -2, 61, 165), (-1, 1, 18, 165),
    (-1, 1, 3, 62), (-1, 1, 63, 64), (0, 1, 65, 165), (1, -4, 21, 22),
    (0, 0, 23, 66), (-1, 1, 67, 165), (-1, 1, 68, 69), (-1, 1, 70, 165),
    (0, -3, 71, 72), (-1, 1, 73, 19), (-2, 1, 74, 165), (-1, 1, 75, 76),
    (-1, -3, 77, 78), (-2, 0, 79, 165), (1, 0, 80, 9), (-1, 1, 63, 81),
    (0, 1, 82, 165), (0, -4, 83, 17), (-1, -3, 84, 165), (-1, 0, 85, 86),
    (-1, 1, 87, 165), (0, -1, 88, 31), (-1, 1, 37, 165), (-1, -3, 89, 90),
    (-1, 1, 91, 92), (-1, -1, 93, 165), (1, 0, 94, 95), (0, 0, 63, 96),
    (-1, 1, 73, 165), (-1, 1, 3, 97), (0, -3, 30, 72), (1, 0, 98, 99),
    (0, 0, 63, 165), (0, 1, 100, 101), (0, -1, 102, 165), (0, 1, 103, 104),
    (-1, 1, 105, 106), (0, 0, 107, 165), (0, 1, 108, 109), (0, -1, 110, 19),
    (0, 1, 111, 101), (0, -1, 102, 112), (-1, 1, 113, 165), (-1, 1, 114, 115),
    (0, -2, 116, 43), (0, 0, 55, 117), (-1, 1, 63, 165), (-1, 1, 118, 119),
    (0, -2, 120, 165), (0, 1, 8, 9), (-1, 1, 121, 76), (-2, -2, 77, 165),
    (-1, 1, 122, 165), (-1, -3, 7, 165), (-1, 1, 123, 124), (-2, -2, 125, 165),
    (-1, 1, 126, 90), (-2, 1, 127, 165), (0, -2, 128, 69), (-1, 1, 129, 130),
    (-2, 1, 131, 165), (1, -2, 48, 49), (0, 0, 132, 165), (-1, 1, 103, 133),
    (-1, 1, 134, 106), (-2, -3, 15, 165), (0, 1, 135, 136), (-1, 1, 137, 90),
    (-1, 1, 129, 165), (-1, 1, 138, 69), (-1, 1, 129, 139), (0, 1, 15, 165),
    (0, -4, 16, 17), (-1, -3, 77, 165), (-1, 1, 122, 19), (0, -1, 74, 165),
    (0, 1, 53, 12), (1, 0, 135, 95), (-1, 1, 140, 141), (1, -2, 93, 142),
    (0, 0, 143, 165), (0, 1, 144, 101), (-1, 1, 140, 117), (1, 2, 145, 146),
    (0, -4, 23, 92), (-1, 0, 83, 147), (-1, 1, 148, 165), (0, -1, 149, 150),
    (-1, 1, 151, 119), (0, 1, 131, 165), (1, -4, 48, 49), (-1, 1, 152, 76),
    (-2, -2, 153, 165), (-1, 1, 28, 154), (-1, 1, 148, 92), (0, 0, 148, 165),
    (-1, 1, 70, 76), (-1, -3, 153, 165), (-1, 1, 121, 165), (-1, -2, 71, 72),
    (-1, 1, 44, 90), (0, 0, 107, 155), (-1, 1, 156, 165), (-1, 1, 157, 165),
    (-1, 1, 53, 119), (0, -2, 120, 158), (-1, 1, 159, 165), (-1, 1, 160, 19),
    (1, 0, 40, 161), (0, 1, 118, 12), (-1, -1, 84, 165), (-1, 1, 134, 165),
    (-1, -3, 162, 49), (-1, -2, 30, 72), (-1, 1, 13, 165), (-1, -2, 48, 49),
    (-1, 1, 163, 29), (-2, -2, 84, 165), (0, 0, 132, 66), (-1, 1, 87, 164),
    (0, -2, 116, 165)
)


def pair(n):
    """Return the nth pair in increasing order of its smaller entry."""
    if n < 0:
        raise ValueError("negative index")
    weights = [1, 2]
    while weights[-1] <= n:
        weights.append(weights[-1] + weights[-2])
    p = c = s = 0
    for weight in reversed(weights):
        bit = int(n >= weight)
        n -= bit*weight
        p, c, s = c+bit, c+p+2*bit, TABLE[s][2+bit]
    a, d = TABLE[s][:2]
    return c+a, c+a+p+d


def is_one(x, y):
    """Membership for two nonnegative pile sizes."""
    if x < 0 or y < 0:
        raise ValueError("negative pile size")
    x, y = sorted((x, y))
    return any(pair(n) == (x, y) for n in range(max(0, y-x-2), y-x+5))


def verify():
    """Close all radius-six neighborhoods under substitution."""
    R = 6
    rows = [((a, d), (u,) if v == 165 else (u, v)) for a, d, u, v in TABLE]
    if not __debug__:
        raise RuntimeError("Do not run with -O")
    assert R >= 6 and len(rows) == 165
    A = [v[0] for v, w in rows]
    D = [v[1] for v, w in rows]
    S = [w for v, w in rows]
    L = [len(w) for w in S]
    assert A[0] == 0 and S[0][0] == 0 and L[0] == 2
    for i, w in enumerate(S):
        assert -2 <= A[i] <= 1 and -4 <= D[i] <= 2
        assert 1 <= L[i] <= 2 and all(0 <= j < len(rows) for j in w)
        assert [L[j] for j in w] == [2, 1][:L[i]]
    # Left padding is -1. Its image is one padding symbol.
    S.append((-1,))
    def expand(w):
        return tuple(u for v in w for u in S[v])
    def positions(w):
        """Offset -> C(center+offset) - C(center), for existing indices."""
        e = {0: 0}
        for h in range(1, R+1):
            e[h] = e[h-1] + L[w[R+h-1]]
        for h in range(-1, -R-1, -1):
            if w[R+h] < 0:
                break
            e[h] = e[h+1] - L[w[R+h]]
        return e
    first = (0,)
    while len(first) <= R:
        first = expand(first)
    start = (-1,)*R + first[:R+1]
    seen, todo, edges = {start}, deque([start]), 0
    while todo:
        v = todo.popleft()
        P = positions(v)
        image = expand(v)
        for t in range(L[v[R]]):
            edges += 1
            j = len(expand(v[:R])) + t
            w = image[j-R:j+R+1]
            assert len(w) == 2*R+1 and w[R] >= 0
            if w not in seen:
                seen.add(w)
                todo.append(w)
            E = positions(w)
            a = {h: E[h]+A[w[R+h]] for h in E}
            d = {h: h+D[w[R+h]] for h in E}
            # Strict growth, nonnegative difference, permutation of differences.
            assert a[0] < a[1] and d[0] in E
            assert list(d.values()).count(0) == 1
            # Partition the endpoints in [a_n,a_{n+1}).
            upper = [P[h]+h+A[v[R+h]]+D[v[R+h]]-2*t for h in P]
            for x in range(a[0], a[1]):
                assert upper.count(x) == int(x != a[0] or d[0]-1 not in E)
            # P on diagonal n+delta has this first-coordinate offset.
            def z(delta):
                return E[delta-1]+1 if delta-1 in E else E[delta]
            assert a[0] != z(d[0])
            for delta in range(-4, d[0]):
                if delta not in E or a[0] == z(delta):
                    continue
                assert any(h < 0 and (d[h] == delta or a[h]+d[h] == a[0]+delta)
                           for h in E)
    return len(seen), edges


if __name__ == "__main__":
    print("Windows and transitions:", verify())
