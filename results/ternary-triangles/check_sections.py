"""Exact small sections for the ternary distance-three density bound.

Use Python 3.10+ with assertions enabled. No solver, files or network.
Words and sets are represented by lexicographic indices and bit masks.
"""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def mask(items):
    return sum(1 << i for i in items)


def members(s):
    while s:
        one = s & -s
        yield one.bit_length() - 1
        s ^= one


def count(s):
    return s.bit_count()


class Cube:
    def __init__(self, k):
        self.k = k
        self.v = list(product(range(3), repeat=k))
        self.full = (1 << len(self.v)) - 1
        self.pairs = list(combinations(range(k), 2))
        self.adj, self.far, self.two, self.three = [], [], [], []
        self.d = []
        for x in self.v:
            cuts = [tuple(j for j in range(k) if x[j] != y[j]) for y in self.v]
            self.d.append(list(map(len, cuts)))
            self.adj.append(mask(i for i,t in enumerate(cuts) if len(t) == 1))
            self.far.append(mask(i for i,t in enumerate(cuts) if len(t) == 3))
            self.two.append([mask(i for i,t in enumerate(cuts) if t == p)
                             for p in self.pairs])
            self.three.append([mask(i for i,t in enumerate(cuts) if t == p)
                               for p in combinations(range(k), 3)])

    def scores(self, s):
        n = count(s)
        u = a = excess = weight = 0
        for i in members(s):
            a += count(s & self.adj[i])
            u += len(self.three[i]) - count(s & self.far[i])
            for z in self.three[i]:
                assert count(s & z) <= 1
            for j in members(s & self.far[i]):
                assert not (s & self.far[i] & self.far[j])
            lists = [[] for j in range(self.k)]
            for pair, z in zip(self.pairs, self.two[i]):
                choices = list(members(z & s))
                t = len(choices)
                double = any(self.d[j][l] == 2 for j,l in combinations(choices, 2))
                excess += t - bool(t) - double
                if self.k == 4:
                    for j in pair:
                        if t == 1:
                            label = (self.v[choices[0]][j] - self.v[i][j]) % 3
                        else:
                            label = {0: 0, 2: 3, 3: 4, 4: 4}[t]
                        lists[j].append(label)
            if self.k == 4:
                for star in lists:
                    weight += star_weight(tuple(sorted(star)))
        return n, u, a, excess, weight


def star_weight(z):
    # 0 = empty, 1 and 2 = singleton signs, 3 = two, 4 = more.
    if z in ((0,0,3), (1,1,3), (1,2,3), (2,2,3)):
        return 19
    if z == (0,1,2):
        return 18
    if z in ((0,1,3), (0,2,3)):
        return 11
    if z == (3,3,3):
        return 9
    return 0


def check_three():
    c = Cube(3)

    def extend(s, available):
        yield s
        for x in members(available):
            available ^= 1 << x
            mate = s & c.far[x]
            if count(mate) > 1:
                continue
            left = available
            if mate:
                j = mate.bit_length() - 1
                left &= ~(c.far[x] | c.far[j])
            yield from extend(s | (1 << x), left)

    total = 0
    for s in extend(1, c.full ^ 1):
        n, u, a, excess, _ = c.scores(s)
        assert 2*excess <= a + 3*u, (n, u, a, excess, s)
        total += 1
    assert total == 8196
    print("Three-coordinate sections through zero:", total)


def check_four():
    c = Cube(4)
    block = {}
    for i in range(81):
        for j in members(c.far[i]):
            t = next(k for k,z in enumerate(c.three[i]) if z & (1 << j))
            block[i,j] = c.three[i][t] | c.three[j][t] | (c.far[i] & c.far[j])

    def insert(s, available, x):
        assert available & (1 << x)
        available ^= 1 << x
        for j in members(s & c.far[x]):
            available &= ~block[x,j]
        return s | (1 << x), available

    def extend(s, available):
        missed = 0
        options = None
        for i in members(s):
            for z in c.three[i]:
                if count(s & z) > 1:
                    return
                if s & z:
                    continue
                possible = available & z
                if not possible:
                    missed += 1
                    if missed > 16:
                        return
                elif options is None or count(possible) < count(options):
                    options = possible
        if options is None:
            yield s
            # Also allow extensions with new connected components.
            options = available
            skip = False
        else:
            skip = missed < 16
        for x in members(options):
            yield from extend(*insert(s, available, x))
            available ^= 1 << x
        if skip:
            # A branch without a mate forbids the entire candidate set.
            yield from extend(s, available)

    totals = Counter()
    for negatives in range(3):
        s, left = 1, c.full ^ 1
        for j in range(4):
            x = c.v.index(tuple(0 if k == j else 1 + (j < negatives)
                                for k in range(4)))
            s, left = insert(s, left, x)
        for t in extend(s, left):
            n = count(t)
            u = 4*n - sum(count(c.far[i] & t) for i in members(t))
            if u >= n:
                continue
            n, u, a, excess, weight = c.scores(t)
            assert 100*u + 36*a - 40*excess + weight >= 70*n, t
            totals[u] += 1
    print("Four-coordinate leaves by deficit:", sorted(totals.items()))


if __name__ == "__main__":
    check_three()
    check_four()
