"""Exact check of a dissection bound for two copies of a polyomino.

Run with ordinary Python 3, assertions enabled. No external data or packages.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

D = ((1, 0), (0, 1), (-1, 0), (0, -1))
C = ((0, 0), (1, 0), (1, 1), (0, 1))


def canonical(cells):
    """Quotient by grid isometries. Reflect both source and target if needed."""
    def normal(image):
        u = min(x for x, y in image)
        v = min(y for x, y in image)
        return tuple(sorted((x-u, y-v) for x, y in image))
    return min(normal([(i*x, j*y) if k else (j*y, i*x) for x, y in cells])
               for i in (-1, 1) for j in (-1, 1) for k in (0, 1))


def children(cells):
    for x, y in cells:
        for u, v in D:
            q = (x+u, y+v)
            if q not in cells:
                yield canonical(cells+(q,))


def trees(cells):
    """Use breadth first search. Each corner fan knows its opposite fans."""
    index = {p: i for i, p in enumerate(cells)}
    tree = [{} for _ in cells]
    order = [0]
    seen = {0}
    for i in order:
        x, y = cells[i]
        for k, (u, v) in enumerate(D):
            j = index.get((x+u, y+v))
            if j is not None and j not in seen:
                tree[i][k], tree[j][k^2] = j, i
                seen.add(j)
                order.append(j)
    assert len(order) == len(cells)
    labels, fans = {}, []
    for i in order:
        for d, j in tree[i].items():
            if (j, 0) in labels:
                labels[i, (d+1)%4] = labels[j, d]
                labels[i, (d+2)%4] = labels[j, (d+3)%4]
        for k in range(4):
            if (i, k) not in labels:
                labels[i, k] = len(fans)
                fans.append({})
            fans[labels[i, k]][k] = i
    assert len(fans) == 2*len(cells)+2
    return tree, [[(k, labels[i, k^2], i) for k, i in fan.items()] for fan in fans]


def add(p, q):
    return (p[0]+q[0], p[1]+q[1])


def turn(p, r):
    x, y = p
    return ((x, y), (-y, x), (-x, -y), (y, -x))[r]


def triangle(p, k):
    return (p, add(p, D[k]), add(p, D[(k+1)%4]))


def center(cell):
    x, y = cell
    return (x-y, x+y)


def connected(start, graph):
    todo, seen = [start], {start}
    for i in todo:
        for j in graph[i]:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return seen


def polygon(tiles):
    incidents, adj, boundary = defaultdict(list), defaultdict(set), defaultdict(set)
    for i, t in enumerate(tiles):
        for e in combinations(t, 2):
            incidents[tuple(sorted(e))].append(i)
    for (p, q), ids in incidents.items():
        if len(ids) == 2:
            i, j = ids
            adj[i].add(j)
            adj[j].add(i)
        else:
            assert len(ids) == 1
            boundary[p].add(q)
            boundary[q].add(p)
    return (len(connected(0, adj)) == len(tiles)
            and all(len(v) == 2 for v in boundary.values())
            and len(connected(next(iter(boundary)), boundary)) == len(boundary))


def verify(cells, pieces):
    """Independent of the search, using only explicit coordinates."""
    source = {(sum(add(p, c))%2, triangle(add(p, c), k))
              for p in cells for k, c in enumerate(C)}
    target = {triangle(center(p), k) for p in cells for k in range(4)}
    assert len(source) == len(target) == 4*len(cells)
    assert len(pieces) <= len(cells)+3
    for copy, r, v, tiles in pieces:
        assert r in range(4) and tiles and polygon(tiles)
        for t in tiles:
            source.remove((copy, t))
            target.remove(tuple(add(turn(a, r), v) for a in t))
    assert not source and not target


def dissection(cells):
    tree, fans = trees(cells)
    m = len(fans)
    cols = [set() for _ in range(m+4*len(cells))]
    rows = {}
    for i in range(m):
        for j in range(len(cells)):
            for r in range(4):
                todo = [(i, j, None)]
                mask = 0
                for a, b, prev in todo:
                    if mask & (1 << a):
                        break
                    mask |= 1 << a
                    for k, opposite, _ in fans[a]:
                        h = (k+r)%4
                        bit = 1 << (m+4*b+h)
                        if mask & bit:
                            break
                        mask |= bit
                        if h in tree[b] and opposite != prev:
                            todo.append((opposite, tree[b][h], a))
                    else:
                        continue
                    break
                else:
                    rows[mask] = (todo, r)
                    bits = mask
                    while bits:
                        cols[(bits & -bits).bit_length()-1].add(mask)
                        bits &= bits-1
    choices = [sorted(col, key=lambda x: (-bin(x).count('1'), x)) for col in cols]

    @lru_cache(None)
    def piece(row):
        todo, r = rows[row]
        tiles = [triangle(add(cells[i], C[k]), k)
                 for a, b, prev in todo for k, opposite, i in fans[a]]
        if not polygon(tiles):
            return None
        p = tiles[0][0]
        x, y = center(cells[todo[0][1]])
        u, v = turn(p, r)
        return sum(p)%2, r, (x-u, y-v), tiles

    @lru_cache(None)
    def cover(mask):
        if not mask:
            return ()
        bits, best = mask, None
        while bits:
            a = (bits & -bits).bit_length()-1
            bits &= bits-1
            options = [r for r in choices[a] if mask & r == r]
            if not options:
                return None
            if best is None or len(options) < len(best):
                best = options
            if len(best) == 1:
                break
        for r in best:
            tile = piece(r)
            if tile is not None:
                rest = cover(mask ^ r)
                if rest is not None:
                    return rest+(tile,)
        return None

    result = cover((1 << len(cols))-1)
    piece.cache_clear()
    cover.cache_clear()
    assert result is not None, cells
    return result


def balance():
    h = (0, 3, 6, 9, 12, 15, 16, 17, 20, 23, 26)
    cases = 0
    for d in range(4):
        for sizes in combinations_with_replacement(range(1, 11), d):
            r, q = 1+sum(sizes), 0
            for x in reversed(sizes):
                if r <= 10:
                    break
                r -= x
                q += 1
            assert 16*q+h[r] <= 3+sum(h[i] for i in sizes)
            cases += 1
    print('Balance cases', cases)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Run with assertions enabled')
    balance()
    shapes = {((0, 0),)}
    count = Counter()
    for n, expected in enumerate((1, 1, 2, 5, 12, 35, 108, 369, 1285, 4655), 1):
        assert len(shapes) == expected
        for cells in sorted(shapes):
            pieces = dissection(cells)
            verify(cells, pieces)
            count.update(len(t) for copy, r, v, t in pieces)
        print(n, len(shapes), flush=True)
        if n < 10:
            shapes = {q for p in shapes for q in children(p)}
    print('Pieces', sum(count.values()), 'triangles', sum(k*v for k, v in count.items()))
    print('Piece size distribution', sorted(count.items()))
