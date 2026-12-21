"""Integer certificates for regular graphs without weakly external bisections."""
from collections import Counter
from itertools import combinations
from math import gcd

ROWS = [134492, 258116, 83123, 110705, 18381, 241804, 74651, 82804, 121553,
        158160, 194581, 231169, 58666, 185962, 14230, 15658, 2542, 11811]
P = [9042, 4533, 12651, 2649, 3653, 17060, 8844, 10350, 11898,
     5873, 15341, 12818, 368, 16136, 4155, 9031, 16669, 12949]
N = len(P)
I = range(N)
A = [[(mask >> j) & 1 for j in I] for mask in ROWS]
D = 80803
K = 1


def graph():
    assert N == 18 and sum(P) % 2 == 0 and all(p > 0 for p in P)
    for i in I:
        assert A[i][i] == 0 and all(A[i][j] == A[j][i] for j in I)
        assert sum(a*p for a, p in zip(A[i], P)) == D
    seen = {0}
    for _ in I:
        seen |= {j for i in seen for j in I if A[i][j]}
    assert len(seen) == N
    sums = {0}
    for p in P:
        sums = {s+t for s in sums for t in (p, -p)}
    assert all(v % D for v in sums)
    assert sum(P) == 174020 and min(map(abs, sums)) == 2


def unscaled():
    # A valid bisection for T=1. This checks the lower endpoint.
    x = [9042, 4533, 2599, -2531, -419, 15634, -8844, 7374, 11898,
         -43, -15341, -12304, -368, -1520, -4155, 3143, -16669, 7971]
    assert sum(x) == 0
    for i in I:
        assert abs(x[i]) <= P[i] and (x[i]-P[i]) % 2 == 0
        y = sum(a*b for a, b in zip(A[i], x))
        if x[i] > -P[i]:
            assert y <= 1
        if x[i] < P[i]:
            assert y >= -1


def clear(row, pivot, j):
    # A positive multiple of row minus a multiple of the pivot.
    a, b = pivot[j], row[j]
    if not b:
        return row
    g = gcd(a, b) * (1 if a > 0 else -1)
    a, b = a//g, b//g
    return [a*x-b*y for x, y in zip(row, pivot)]


def reduce_rows(M):
    # A row [l | w] encodes l.x = w.z, z = ((A x)_M, sum(x)).
    rows = [A[i] + [int(i == j) for j in M] + [0] for i in M]
    rows.append([1]*N + [0]*len(M) + [1])
    pivots = []
    for j in M:
        k = next((r for r, v in enumerate(rows) if v[j]), None)
        if k is None:
            continue
        pivot = rows.pop(k)
        pivots.append((j, pivot))
        rows = [clear(v, pivot, j) for v in rows]
    return rows, pivots


def cost(row):
    return K*sum(map(abs, row[N:-1])) + 3*abs(row[-1])


def signs(pure, rows):
    # Global reversal fixes the first pure part positive.
    tight = rows[0]
    pairs = sorted(((tight[i]*P[i], i) for i in pure), key=lambda t: -abs(t[0]))
    rem = [cost(tight)//(3*K)]
    for a, _ in reversed(pairs):
        rem.append(rem[-1]+abs(a))
    rem.reverse()
    s = [0]*N

    def walk(k, val):
        if abs(val) > rem[k]:
            return
        if k == len(pairs):
            if all(3*K*abs(sum(row[i]*s[i] for i in pure)) <= cost(row) for row in rows):
                yield s[:]
            return
        a, i = pairs[k]
        s[i] = P[i]
        yield from walk(k+1, val+a)
        if k > 0:
            s[i] = -P[i]
            yield from walk(k+1, val-a)
    yield from walk(0, 0)


def reject(M, pure, s, pivots):
    def fails(row, b, k):
        # Test row.x <= b*T+k against reduced equations.
        for j, v in pivots:
            if row[j]:
                multiplier = abs(v[j])//gcd(v[j], row[j])
                b *= multiplier
                k *= multiplier
                row = clear(row, v, j)
        if any(row[j] for j in M):
            return False
        gap = sum(row[i]*s[i] for i in pure)-b
        return 3*K*gap > K*k+cost(row)

    for j in M:
        for eps in (1, -1):
            row = [eps*int(i == j) for i in I] + [0]*(len(M)+1)
            if fails(row, P[j], 0):
                return 'box'
    for j in pure:
        eps = 1 if s[j] > 0 else -1
        row = [eps*v for v in A[j]] + [0]*(len(M)+1)
        if fails(row, 0, 1):
            return 'external'
    raise AssertionError((M, s))


def check():
    graph()
    unscaled()
    subsets = 0
    total = Counter()
    for m in range(1, N):
        tally = Counter()
        for M in combinations(I, m):
            pure = [i for i in I if i not in M]
            rows, pivots = reduce_rows(M)
            subsets += 1
            for s in signs(pure, rows):
                tally[reject(M, pure, s, pivots)] += 1
        total.update(tally)
        print(m, tally['box'], tally['external'], flush=True)
    assert subsets == 2**N-2
    assert total == {'box': 3019, 'external': 18}
    print(subsets, 'subsets', total)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    check()
