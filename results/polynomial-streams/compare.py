"""Exact comparison below n^k, for finite presentations as in README, Sections 4-5.

Use geq(k, A, B) for the question "does A transduce B?" Each presentation
is a sequence of nonempty rows. Each row is a list of (site, mass) pairs.
Use integers, strings or fractions. The algorithm favors clarity over speed.
Run this file to execute examples, including a finite-scale obstruction.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, floor, ceil
from collections import deque


def rat(x):
    if isinstance(x, float):
        raise TypeError("supply rational data as integers, strings or fractions")
    return F(x)


def check(rows):
    rows = tuple(tuple(sorted((rat(x), rat(w)) for x, w in r)) for r in rows)
    if not rows or not all(rows):
        raise ValueError("empty presentation or row")
    for r in rows:
        if len({x for x, _ in r}) != len(r):
            raise ValueError("combine equal sites before comparing")
        if min(w for _, w in r) <= 0 or sum(w for _, w in r) != 1:
            raise ValueError("each row must be a positive probability")
    sites = [x for r in rows for x, _ in r]
    if sorted(set(sites)) != sites or sites[-1] >= sites[0]+1:
        raise ValueError("rows must be strictly ordered, including translates")
    return rows


def shift(r, q):
    return tuple((x+q, w) for x, w in r)


def at(rows, i):
    q, j = divmod(i, len(rows))
    return shift(rows[j], q)


def mean(r):
    return sum(x*w for x, w in r)


def moment(r, k, a=1):
    return tuple(sum(w*(a*x)**d for x, w in r) for d in range(k))


def positive_solution(columns, rhs):
    """Test a linearly independent support via exact Gauss-Jordan elimination."""
    n = len(columns)
    m = [list(v) for v in zip(*columns, rhs)]
    for j in range(n):
        i = next((i for i in range(j, len(m)) if m[i][j]), None)
        if i is None:
            return False
        m[j], m[i] = m[i], m[j]
        m[j] = [x / m[j][j] for x in m[j]]
        for r in range(len(m)):
            if j != r and m[r][j]:
                m[r] = [x - m[r][j]*y for x, y in zip(m[r], m[j])]
    return all(row[-1] > 0 for row in m[:n]) and all(row[-1] == 0 for row in m[n:])


def layer(k, A, B, a, j):
    lo, hi = [a*mean(at(B, t)) for t in (j-1, j+1)]
    columns = {}
    for r, row in enumerate(A):
        c = mean(row)
        for q in range(floor(lo-c)+1, ceil(hi-c)):
            columns[r+q*len(A)] = moment(shift(row, q), k)
    rhs = moment(at(B, j), k, a)
    # A minimal nonempty support is independent (the first coordinate is 1).
    # Removing unused rows preserves both strict ordering constraints.
    options = set()
    for size in range(1, min(k, len(columns))+1):
        for ids in combinations(sorted(columns), size):
            if positive_solution([columns[i] for i in ids], rhs):
                options.add((ids[0], ids[-1]))
    return sorted(options)


def fixed(k, A, B, a):
    """Test a single positive rational scale for normalized presentations."""
    a = rat(a)
    if a <= 0 or a*len(A) < len(B):
        return False
    period, delta = len(B)*a.denominator, len(A)*a.numerator
    layers = []
    for j in range(period):
        options = layer(k, A, B, a, j)
        if not options:
            return False
        layers.append(options)
    # Remove sources until the graph is empty or contains a cycle.
    adj = {(j, r): [] for j, choices in enumerate(layers) for r in choices}
    deg = dict.fromkeys(adj, 0)
    for (j, r), out in adj.items():
        t = (j+1) % period
        for s in layers[t]:
            if r[1] < s[0] + (delta if t == 0 else 0):
                out.append((t, s))
                deg[t, s] += 1
    queue = deque(v for v in deg if deg[v] == 0)
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            deg[w] -= 1
            if deg[w] == 0:
                queue.append(w)
    return any(deg.values())


def distances(rows):
    return {y-x for r in rows for (x, _), (y, _) in combinations(r, 2)}


def subset_scale(D, E):
    """Is there a positive rational a with a(D+Z) contained in E+Z?"""
    h = 1
    for x in D:
        h = h*x.denominator // gcd(h, x.denominator)
    for q in range(1, len(E)+1):
        for p in range(1, h*q+1):
            if gcd(p, q) != 1:
                continue
            if all((F(p, q)*(x+j)) % 1 in E for x in D for j in range(q)):
                return True
    return False


def geq(k, A, B):
    if type(k) is not int or k < 1:
        raise ValueError("positive integral k required")
    A, B = check(A), check(B)
    rigid = [r for r in B if 2*len(r) <= k-1]
    if not rigid:
        return True
    D = {x % 1 for r in rigid for x, _ in r}
    E = {r[0][0] % 1 for r in A if len(r) == 1}
    if subset_scale(D, E):
        return True
    candidates = {u/v for u in distances(A) for v in distances(rigid)}
    return any(fixed(k, A, B, a) for a in sorted(candidates))


def tests():
    a = [[(0, "1/2"), ("1/4", "1/2")]]
    b = [[(0, "1/2"), ("1/8", "1/2")]]
    c = [[(0, "1/3"), ("1/8", "2/3")]]
    assert geq(5, a, b) and not geq(5, b, a) and not geq(5, a, c)
    assert geq(4, a, c) and geq(4, c, a)
    assert fixed(5, check(a), check(b), 2)
    assert not fixed(5, check(a), check(c), 2)
    # Scale 1/2, alternating two rows. At this scale the wrap shifts the
    # target by two periods and the source by one.
    double = [[(0, "1/2"), ("1/8", "1/2")],
              [("1/2", "1/2"), ("5/8", "1/2")]]
    assert fixed(5, check(double), check(a), "1/2")
    assert geq(5, double, a) and geq(5, a, double)
    mixed = [[(-2, 1)], [("-3/2", "1/2"), ("-5/4", "1/2")]]
    pure = [[(0, 1)]]
    assert geq(3, mixed, pure) and geq(3, pure, mixed)
    assert geq(5, mixed, pure) and geq(5, pure, mixed)
    # Without enough singleton positions the inclusion test fails.
    assert not geq(5, a, pure)
    assert geq(3, mixed, [[("1/3", 1)]])
    for u in range(1, 12):
        for v in range(1, 12):
            assert geq(3, [[(F(1, u), 1)]], [[(F(1, v), 1)]]) == (v % u == 0)
    # For each handful of presentations check reflexivity, transitivity
    # and the known cone top at several orders.
    examples = [a, b, c, double, pure, mixed, [[("1/4", 1)]],
                [[(0, 1)], [("1/4", 1)]], [[(0, 1)], [("1/2", 1)]]]
    for k in range(1, 9):
        order = [[geq(k, x, y) for y in examples] for x in examples]
        assert all(order[4])
        for i, r in enumerate(order):
            assert r[i]
            for j, yes in enumerate(r):
                if yes:
                    assert all(not le or r[t] for t, le in enumerate(order[j]))
    print("Passed exact examples, 121 divisibility checks and 8 order matrices.")


if __name__ == "__main__":
    tests()
