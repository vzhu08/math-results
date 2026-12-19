"""Finite exact-arithmetic tests for the cyclic upper and adaptive lower bounds."""
from fractions import Fraction as F


def upper(p, cycles):
    # f(x)=((sum x_i)^2+sum x_i^2)/4. Track all scalar rows, including the output.
    x0 = list(map(F, range(1, p+1)))
    y = z = x0
    rows = []
    answers = []
    yr = zr = [F(0)]*(p*cycles)

    def combine(alpha, u, beta, v):
        return [alpha*a+beta*b for a, b in zip(u, v)]

    def realized(row):
        x = x0.copy()
        for i, g in enumerate(answers):
            x[i % p] -= row[i]*g
        assert not any(row[len(answers):])
        return x

    for j in range(1, cycles+1):
        a = F(j, 2)
        A = F(j*(j+1), 4)
        assert A >= a*a
        x = combine(1-a/A, y, a/A, z)
        row = combine(1-a/A, yr, a/A, zr)
        for i in range(p):
            rows.append(row)
            assert realized(row) == x
            answers.append((sum(x)+x[i])/2)
        yr, zr = row.copy(), zr.copy()
        for i in range(len(answers)-p, len(answers)):
            yr[i] += F(1, p)
            zr[i] += a/p
        y = [v-(sum(x)+v)/(2*p) for v in x]
        z = [v-a*(sum(x)+u)/(2*p) for u, v in zip(x, z)]
        assert realized(yr) == y and realized(zr) == z
    assert len(rows) == p*cycles


def replay(p, cycles, seed):
    # Local basis entries are indexed by integers. Each hidden direction
    # uses a different slot per selected block. Use t_j/sqrt(q) so that
    # t_0/sqrt(q)=1, R^2=q*M, and all arithmetic stays rational.
    N, r, q = p*cycles, (p+1)//2, p//2
    M = (N+r-1)//r
    assert 2*q >= 1 and 3*q >= p and M <= 2*cycles
    assert q*(8*cycles+3-M+1) >= 2*(N+1)
    support, history = [], []
    space = range(N+M+1)
    used = [set() for _ in range(p)]

    def oracle(u, block):
        t = [F(1)]+[sum(u.get(k, 0) for k in S)/F(q) for S in support]
        t += [F(0)]*(M-len(support))
        dif = [b-a for a, b in zip(t, t[1:])]
        value = F(q*q, 8)*sum(v*v for v in dif)
        grad = {}
        for j, S in enumerate(support):
            for b, h in S:
                if b == block:
                    d = F(q, 4)*(dif[j]-(dif[j+1] if j+1 < M else 0))
                    if d:
                        grad[b, h] = d
        return value, grad

    u = {}
    for j in range(M):
        visited = set()
        for i in range(j*r, min((j+1)*r, N)):
            b = seed % p
            visited.add(b)
            u = dict(u)
            u[(b, (seed+i) % (N+M+1))] = F((seed % 11)-5, 3)
            for c, h in u:
                used[c].add(h)
            value, grad = oracle(u, b)
            history.append((u, b, value, grad))
            seed = (seed*17+value.numerator+sum(v.numerator for v in grad.values())) % 65537
            u = {**u, **{k: u.get(k, 0)-v for k, v in grad.items()}}
        if j == M-1:
            for c, h in u:
                used[c].add(h)
        S = []
        for c in sorted(set(range(p))-visited)[:q]:
            h = next(h for h in space if h not in used[c])
            S.append((c, h))
            used[c].add(h)
        support.append(S)
    for point, b, val, grad in history:
        assert oracle(point, b) == (val, grad)
    assert oracle(u, 0)[0] >= F(q*q, 8*M)
    assert oracle({k: 1 for S in support for k in S}, 0)[0] == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for p in range(2, 11):
        for K in range(1, 7):
            upper(p, K)
            for seed in range(5):
                replay(p, K, seed)
    print("54 fixed-row checks and 270 adaptive transcript replays passed")
