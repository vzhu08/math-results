"""Necessary line-profile inequalities for exact Walsh width 63 at d = 64.

Run with Python 3.7 or newer, assertions enabled. No floating-point arithmetic.
This certificate checks the finite comparisons in the paper. It does not
decide whether a real-factor realization exists.
"""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from bisect import bisect_right, bisect_left

G = [[sum(bin(i).count("1") >= t for i in range(x)) for x in range(65)]
     for t in range(5)]
RANK = [x - g for x, g in enumerate(G[4])]
COST = [x ** x for x in range(65)]


def ceil64(k, r):
    return (64*k+r-1)//r


def support(x, k):
    """Lower support bound at pivot k after trimming to rank RANK[x]."""
    if not k:
        return 0
    r = RANK[x]
    d = r - k
    choices = []
    for h in range(x-r+1):  # actual binary nullity
        q = x-h
        low = max(ceil64(q-d, q), bisect_left(G[3], q-d))
        if h == 1 and x <= 23 and d < 15:
            low = max(low, ceil64(x-d, x))
        if (h == 2 and x <= 27 or h == 3 and x <= 29 or 4 <= h and x <= 32):
            z = (0, 0, 22, 25, 26, 26, 26)[h]
            low = max(low, 2*bisect_left(G[2], z-d))
        choices.append(low)
    return min(choices)


S = [[support(x, k) for k in range(RANK[x]+1)] for x in range(37)]


def positive(total=64, least=16):
    yield ()
    for x in range(least, total+1):
        for rest in positive(total-x, x):
            yield (x,) + rest


@lru_cache(None)
def pair_bound(p, cap):
    """One orientation. cap bounds the size of each omitted small group."""
    g = G[4]
    bound = sum(g[x+y] for x, y in combinations(p, 2))
    bound += (64-len(p))*sum(g[x] for x in p)
    rem = 64-sum(p)
    if rem:
        bound += max(rem*sum(g[x+t]-g[x] for x in p)//t
                     for t in range(1, min(rem, cap)+1))
        if cap >= 8:
            bound += rem*rem//30
    return bound


def two_lines():
    assert all(15*G[4][x+y] <= x*y for x in range(16) for y in range(16))
    table = Counter()
    cases = 0
    for p in positive():
        for q in positive():
            left = 64-sum(p)-sum(q)+len(p)*len(q)
            if left < 0:
                continue
            cases += 1
            w = sum(min(2, G[4][x]) for x in p+q)
            upper = (pair_bound(p, min(15, left+len(q)))
                     + pair_bound(q, min(15, left+len(p))))
            table[w] = max(table[w], upper)
            assert upper <= 766+310*(4-w)
    assert cases == 3170
    return dict(sorted(table.items()))


def profiles(n=64, cap=36, losses=0, cost=1):
    """All partitions with entropy sum <=192 and at least two possible losses."""
    if n == 0:
        if losses >= 2:
            yield ()
        return
    least = 16 if losses < 2 else 1
    for x in range(least, min(n, cap)+1):
        if cost*COST[x] > 2**192:
            break
        for rest in profiles(n-x, x, losses+G[4][x], cost*COST[x]):
            yield (x,) + rest


@lru_cache(None)
def starts(x, y, total, v):
    """List (axis count, maximum first pivot) with enough remaining capacity."""
    need = total - 63 + v
    out = []
    for a in range(v+1):
        k = bisect_right(S[x], a)-1
        if 64*(need-k) <= (total-RANK[x])*v + (v-a)*RANK[y]:
            out.append((a, k))
    return out


@lru_cache(None)
def can_finish(tail, v, a, need, spare):
    if need <= 0:
        return True
    if not tail:
        return False
    if 64*need > sum(RANK[x] for x in tail)*v + spare*RANK[tail[0]]:
        return False
    x = tail[0]
    if x == 1:
        return need <= len(tail) and need*(64-a) <= spare+len(tail)*(v-a)
    for k in range(bisect_right(S[x], spare+v)-1, -1, -1):
        if can_finish(tail[1:], v, a, need-k, spare+v-max(a, S[x][k])):
            return True
    return False


def parameters(p, v):
    """Possible axes and first two trimmed pivots, maximizing the first."""
    total = sum(RANK[x] for x in p)
    need = total-63+v
    if 64*need > v*total:
        return
    x, y = p[:2]
    for a, k in starts(x, y, total, v):
        for j in range(bisect_right(S[y], 2*v-a)):
            spare = 2*v-a-max(a, S[y][j])
            if can_finish(p[2:], v, a, need-k-j, spare):
                yield a, k, j


def half_spaces():
    """Possible numbers of axes from the five-bit part of a large group."""
    def axes(x, z, rest_max):
        return [a for a in range(33) if
                64*(z-G[2][a//2]) <= 32*x - 64 + (32-a)*rest_max]
    for x in range(28, 32):
        assert axes(x, 25, 15) == ([32] if x >= 30 else [])
        if x >= 30:
            assert not axes(x, 26, 15)
    for x in range(32, 35):
        assert axes(x, 26, 5) == ([30, 31, 32] if x == 34 else [32])


def verify():
    half_spaces()
    assert COST[37] > 2**192
    print('pair bound', two_lines(), flush=True)
    assert all(s == sorted(s) for s in S)
    pool = list(profiles())
    assert len(pool) == 49999
    print("pool", len(pool))
    cases = 0
    for v in range(21, 64):
        counts = Counter()
        for p in pool:
            for a, k, j in parameters(p, v):
                cases += 1
                if p[:3] == (16, 16, 16):
                    assert p[3:] == (1,)*16
                    counts["triple"] += 1
                elif v == 32:
                    if a == 0:
                        assert 16 <= p[0] == p[1] <= 21 and p[2] < 16
                        assert j == p[0]-1
                        counts[p[0]] += 1
                    else:
                        assert a in (31, 32) and p[0] in (24, 26, 28, 30, 31, 32)
                        assert p[1] < 16 and (2 in p or p == (24,)+(4,)*10)
                        if a == 31:
                            assert p.count(2) >= 2 and p[0] in (30, 32)
                        if a == 32:
                            assert RANK[p[0]]-k + sum((x+1)//2 for x in p[1:]) == 31
                            assert p[0] != 32 or p == (32,)+(2,)*16
                        counts[p[0], a] += 1
                else:
                    x = p[0]
                    assert x == p[1] and x in (16, 20) and p[2] < 16
                    assert a == k == 0 and S[x][j] == 2*v
                    assert 32*(j+1) == v*x
                    counts[x] += 1
        if counts:
            print(v, dict(counts), flush=True)
        can_finish.cache_clear()
    assert cases == 1977
    print('surviving parameter choices', cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the certificate.")
    verify()
