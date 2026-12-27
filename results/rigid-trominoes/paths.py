"""Fifty direct certificates of first-order rigidity, using just directed paths."""
from collections import Counter
from itertools import product

DIR = ((1,0), (0,1), (-1,0), (0,-1))
def decode(ids):
    assert len(ids) == 13 and all(0 <= t < 196 for t in ids)
    tiles = [{(k // 4 % 7 + j % 2, k // 28 + j // 2)
              for j in range(4) if j != k % 4} for k in ids]
    cells = {p: i for i, tile in enumerate(tiles) for p in tile}
    assert len(tiles) == 13 and len(cells) == 39
    assert all(0 <= x < 8 and 0 <= y < 8 for x,y in cells)
    return cells

def relations(cells):
    edge = [set(), set()]
    adj = [set() for _ in range(13)]
    for (x,y), i in cells.items():
        for d,(a,b) in enumerate(DIR):
            q = (x+a, y+b)
            j = cells.get(q, 13 if min(q) < 0 or max(q) > 7 else None)
            if j is None or j == i:
                continue
            if j != 13:
                adj[i].add(j)
            for h in ((y,x)[d%2], (y,x)[d%2]+1):
                p, r = (i,h), (j,h) if j != 13 else (13,0)
                edge[d%2].add((p,r) if d < 2 else (r,p))
    return edge, adj

def closure(edges):
    def reachable(reverse):
        s = {(13,0)}
        while True:
            t = s | {v if not reverse else u for u,v in edges
                     if (u if not reverse else v) in s}
            if s == t:
                return t
            s = t
    return reachable(False) & reachable(True)

def lock(edges):
    known, history = set(), []
    while True:
        zero = list(map(closure, edges))
        if len(known) == 13:
            assert all({k for k,h in z} == set(range(14)) for z in zero)
            return history
        more = {i for z in zero for i,c in Counter(k for k,h in z).items()
                if i < 13 and c > 1} - known
        if not more:
            return None
        for i in more:
            for graph in edges:
                t = {v for pair in graph for v in pair if v[0] == i}
                graph.update(product(t, repeat=2))
        history.append(sorted(more))
        known.update(more)

def color(adj):
    f = []
    def extend():
        i = len(f)
        if i == 13:
            return len(set(f)) == 3
        for c in range(3):
            if f.count(c) == 7 or any(f[j] == c for j in adj[i] if j < i):
                continue
            f.append(c)
            if extend():
                return True
            f.pop()
        return False
    if extend():
        return ''.join(map(str, f))


# Each row gives the radial moment followed by thirteen tile indices.
CASES = """\
1166 0 12 32 44 76 87 96 108 119 133 151 157 181
1182 0 15 32 45 76 87 96 108 119 133 151 157 181
1190 1 12 32 44 76 87 96 108 119 133 151 157 181
1206 1 15 32 45 76 87 96 108 119 133 151 157 181
1214 4 15 29 47 79 85 96 110 116 134 148 158 180
1222 5 15 29 45 76 87 96 108 119 133 151 157 181
1230 5 15 29 47 79 85 96 110 116 134 148 158 180
1246 3 12 35 44 76 87 96 108 119 133 151 157 181
1254 6 15 31 47 79 85 96 110 116 134 148 158 180
1262 0 11 36 59 68 91 100 123 132 155 164 180 189
1270 0 11 43 59 68 91 100 123 132 155 164 180 189
1286 1 11 36 59 68 91 100 123 132 155 164 180 189
1294 1 11 43 59 68 91 100 123 132 155 164 180 189
1310 3 11 36 59 68 91 100 123 132 155 164 180 189
1318 3 11 43 59 68 91 100 123 132 155 164 180 189
1342 3 35 67 89 99 100 113 132 144 154 164 176 189
1374 0 8 23 40 54 62 78 84 97 102 121 145 169
1382 0 9 23 40 54 62 78 84 97 102 121 145 169
1398 0 10 23 40 54 62 78 84 97 102 121 145 169
1406 0 8 23 40 54 61 78 85 97 102 121 145 169
1414 0 8 23 40 54 59 78 91 97 102 121 145 169
1422 0 9 23 40 54 59 78 91 97 102 121 145 169
1430 0 10 23 40 54 61 78 85 97 102 121 145 169
1438 0 32 57 64 96 113 118 128 148 160 170 180 192
1446 0 32 57 64 96 112 121 128 160 170 177 182 192
1454 0 32 57 64 96 112 121 128 160 170 179 185 192
1462 0 32 57 64 96 113 118 128 148 160 168 180 192
1470 0 32 57 64 96 112 121 128 160 168 177 182 192
1478 0 32 57 64 96 112 121 128 160 168 179 185 192
1486 0 32 57 64 96 114 121 128 160 168 176 185 192
1494 0 32 57 64 96 112 121 128 160 168 176 185 192
1502 0 32 57 64 96 112 121 128 160 168 177 185 192
1510 0 32 57 64 96 114 121 128 160 169 174 180 192
1518 0 32 57 64 96 112 121 128 160 169 174 180 192
1526 0 32 57 64 96 112 121 128 160 169 177 185 192
1534 0 32 57 64 96 115 121 128 160 169 174 180 192
1542 0 32 57 64 96 113 121 128 160 169 174 180 192
1550 0 32 57 64 96 113 121 128 160 169 177 185 192
1558 0 8 19 26 50 57 67 74 99 115 121 145 169
1566 0 8 19 26 50 59 67 74 99 115 121 145 169
1574 0 9 19 26 50 59 67 74 99 115 121 145 169
1582 0 10 19 26 50 59 66 74 96 115 121 145 169
1590 0 10 19 26 50 59 67 74 99 115 121 145 169
1598 0 11 19 26 50 59 67 74 99 115 121 145 169
1606 1 6 12 26 50 57 67 74 99 115 121 145 169
1614 1 6 12 26 50 59 67 74 99 115 121 145 169
1622 1 6 14 26 50 57 65 74 96 115 121 145 169
1630 1 6 14 26 50 57 67 74 99 115 121 145 169
1638 1 6 14 26 50 59 67 74 99 115 121 145 169
1646 3 35 57 67 97 113 121 128 160 169 177 185 192
"""

def check():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    moments, depths = set(), Counter()
    for line in CASES.splitlines():
        moment, *ids = map(int, line.split())
        cells = decode(ids)
        assert moment == sum((2*x-7)**2+(2*y-7)**2 for x,y in cells)
        assert moment not in moments
        moments.add(moment)
        edges, adj = relations(cells)
        stages = lock(edges)
        assert stages
        depths[len(stages)] += 1
        labels = color(adj)
        assert labels and set(labels) == set("012")
        assert max(Counter(labels).values()) <= 7
        assert all(labels[i] != labels[j] for i in range(13) for j in adj[i])
        print(moment, *ids, labels)
    assert len(moments) == 50
    print("Rounds", dict(sorted(depths.items())))


if __name__ == "__main__":
    check()
