"""Check a candidate table and evaluate ordinary Wythoff value-two pairs."""
import sys
from collections import deque
from hashlib import sha256
from pathlib import Path


def pair(rows, n):
    """Pair of index n, in increasing order of the smaller pile."""
    if n < 0:
        raise ValueError("Negative index")
    weights = [1, 2]
    while weights[-1] <= n:
        weights.append(weights[-1] + weights[-2])
    p = c = s = 0
    for weight in reversed(weights):
        t = int(n >= weight)
        n -= t*weight
        p, c, s = c + t, c + p + 2*t, rows[s][4+t]
        if s < 0:
            raise ValueError("Invalid transition")
    a, d = rows[s][2:4]
    return c+a, c+a+p+d


def is_two(rows, x, y):
    if x < 0 or y < 0:
        raise ValueError("Negative pile size")
    x, y = sorted((x, y))
    return any(pair(rows, n) == (x, y) for n in range(max(0, y-x-3), y-x+7))


def verify(rows):
    """Check both positive layers without assuming anything about the generator."""
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    assert len(rows) == 6711 and all(len(r) == 6 for r in rows)
    R = 10
    # Rows contain A1, D1, A2, D2, child 0, child 1 (-1 if absent).
    images = [r[4:5] if r[5] == -1 else r[4:] for r in rows]
    size = [len(w) for w in images]
    assert images[0][0] == 0 and size[0] == 2
    assert rows[0][0] == rows[0][2] == 0
    for row, image in zip(rows, images):
        for r in (0, 2):
            assert -2 <= row[r] <= 2 and -6 <= row[r+1] <= 3
        assert all(0 <= s < len(rows) for s in image)
        assert [size[s] for s in image] == [2, 1][:len(image)]

    images.append((-1,))  # The left blank maps to just one blank.

    def expand(w):
        return tuple(s for q in w for s in images[q])

    def offsets(w):
        """Existing offsets h mapped to C(center+h) - C(center)."""
        e = {0: 0}
        for h in range(1, R+1):
            e[h] = e[h-1] + size[w[R+h-1]]
        for h in range(-1, -R-1, -1):
            if w[R+h] == -1:
                break
            e[h] = e[h+1] - size[w[R+h]]
        return e

    start = (0,)
    while len(start) <= R:
        start = expand(start)
    start = (-1,)*R + start[:R+1]
    queue, seen, edges = deque([start]), {start}, 0
    while queue:
        v = queue.popleft()
        P, block = offsets(v), expand(v)
        for t in range(size[v[R]]):
            edges += 1
            j = len(expand(v[:R])) + t
            w = block[j-R:j+R+1]
            assert len(w) == 2*R+1 and w[R] >= 0
            if w not in seen:
                seen.add(w)
                queue.append(w)
            E = offsets(w)
            lower = set()
            for r in (0, 2):
                a = {h: E[h]+rows[w[R+h]][r] for h in E}
                d = {h: h+rows[w[R+h]][r+1] for h in E}
                assert a[0] < a[1] and d[0] in E
                assert list(d.values()).count(0) == 1
                b = [P[h]+h+sum(rows[v[R+h]][r:r+2])-2*t for h in P]
                for x in range(a[0], a[1]):
                    assert b.count(x) == int(x != a[0] or d[0]-1 not in E)
                # Block by any lower layer or by a prior pair in this layer.
                for k in range(-6, d[0]+1):
                    if k not in E:
                        continue
                    z = E[k-1]+1 if k-1 in E else E[k]
                    blocked = a[0] == z or (a[0], k) in lower
                    if k == d[0]:
                        assert not blocked
                    else:
                        assert blocked or any(h < 0 and
                            (d[h] == k or a[h]+d[h] == a[0]+k) for h in E)
                lower.update((a[h], d[h]) for h in E)
    return len(seen), edges


def read_rows(path):
    raw = Path(path).read_bytes().replace(b"\r\n", b"\n")
    print("Table SHA256", sha256(raw).hexdigest())
    return [tuple(map(int, line.split())) for line in raw.splitlines()]


if __name__ == "__main__":
    table = read_rows(sys.argv[1])
    print("Windows and transitions", verify(table))
    print("Pair at index 10^18", pair(table, 10**18))
