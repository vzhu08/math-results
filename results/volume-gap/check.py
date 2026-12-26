"""Small exact tests of the two-level trace comparison using integer minors."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from random import Random


def choose(n, j):
    return factorial(n) // (factorial(j) * factorial(n-j))


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * x * det([v[:i]+v[i+1:] for v in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def check(rows, tight=False):
    n, r = len(rows), len(rows[0])
    s = n-r
    indices = range(n)
    sets = [list(combinations(indices, j)) for j in range(r+1)]
    raw = {I: det([rows[i] for i in I])**2 for I in sets[r]}
    mass = sum(raw.values())
    assert mass
    z = {J: F(sum(p for I, p in raw.items() if set(J) <= set(I)), mass)
         for level in sets for J in level}
    g = [sum(z[J]**2 for J in level) for level in sets]
    c = [F(choose(r, j)**2, choose(n, j)) for j in range(r+1)]
    c[-1] *= F(3*(s+1), 2*(s+2))
    assert all(g[j]*c[j-1] >= g[j-1]*c[j] for j in range(1, r+1))
    # In each two-row slice test the rank-three contraction directly.
    for H in sets[r-2]:
        left = [i for i in indices if i not in H]
        assert 3*sum(z[tuple(sorted(H+(i,)))]**2 for i in left) <= (
            4*(s+2)*sum(z[tuple(sorted(H+e))]**2 for e in combinations(left, 2)))
    best = min(sum(z[J] for J in combinations(I, r-1))/z[I] for I in sets[r] if z[I])
    bound = F(2*r*(s+2), 3)
    assert best <= bound
    if tight:
        assert g == c and best == bound
    for t in [F(1, 11), F(1), F(8), F(500)]:
        def payoff(a):
            return sum((r-j)*v*t**j for j,v in enumerate(a))/sum(
                v*t**j for j,v in enumerate(a))
        # det(I+tP[I,I]) from its principal minors, even at singular P[I,I].
        actual = min(payoff([sum(z[J] for J in combinations(I, j))
                             for j in range(r+1)]) for I in sets[r])
        classical = c[:-1]+[F(1, choose(n,r))]
        assert actual <= payoff(g) <= payoff(c) < payoff(classical)
        if tight:
            assert actual == payoff(c)
        for k in {r, s}:
            m = n-k
            def es(j):
                return sum(F(choose(k, j-i)*choose(m, i), (1+t)**i)
                           for i in range(max(0, j-k), min(j, m)+1))
            assert (k+1)*es(k+1)/es(k) == F(m-r, 1+t)+payoff(classical)
    return best


def solve(G, B):
    """Exact Gauss-Jordan for a positive definite coefficient matrix."""
    n = len(G)
    a = [[F(x) for x in v + w] for v, w in zip(G, B)]
    for k in range(n):
        p = a[k][k]
        assert p > 0
        a[k] = [x / p for x in a[k]]
        for i in range(n):
            if i != k:
                a[i] = [x - a[i][k]*y for x, y in zip(a[i], a[k])]
    return [v[n:] for v in a]


def direct(rows, k, t, tight):
    """Recompute the original trace residual by solving for each k-set."""
    n, r = len(rows), len(rows[0])
    m, s = n-k, n-r
    assert r == min(m, k)
    I = range(n)
    J = range(r)
    gram = [[sum(v[i]*v[j] for v in rows) for j in J] for i in J]
    solved = solve(gram, [list(v) for v in zip(*rows)])
    P = [[sum(v[j]*solved[j][i] for j in J) for i in I] for v in rows]
    if m > k:
        P = [[(i == j)-P[i][j] for j in I] for i in I]
    K = [[(i == j)-t*P[i][j]/(1+t) for j in I] for i in I]
    residuals = []
    for B in combinations(I, k):
        A = [[K[i][j] for j in B] for i in B]
        X = solve(A, [K[i] for i in B])
        residuals.append(sum(K[i][i]-sum(K[i][j]*X[l][i]
                             for l, j in enumerate(B)) for i in I))
    c = [F(choose(r, j)**2, choose(n, j)) for j in range(r+1)]
    c[-1] *= F(3*(s+1), 2*(s+2))
    U = F(m-r, 1+t) + sum((r-j)*v*t**j for j, v in enumerate(c))/sum(
        v*t**j for j, v in enumerate(c))
    assert min(residuals) <= U <= (m+F(2*m*k+r, 3))/(1+t)
    if tight or not t:
        assert min(residuals) == U


if __name__ == "__main__":
    for copies in (2, 3, 4):
        rows = [[1,0], [0,1], [-1,-1]]*copies
        print("n =", len(rows), "sharp inverse cost", check(rows, tight=True))
    for rows in ([[1,0],[0,1],[-1,-1]]*2,
                 [[1,0],[0,1],[0,0],[2,1],[-1,-2]],
                 [[1,0,0],[0,1,0],[0,0,1],[1,1,2],[0,3,-1],[0,1,0],[0,0,0]]):
        for k in {len(rows[0]), len(rows)-len(rows[0])}:
            for t in [F(0), F(2, 3), F(17)]:
                direct(rows, k, t, tight=len(rows) == 6)
    print("18 direct trace comparisons passed")
    rng = Random(570071)
    total = 0
    for r, s in [(2,2), (2,3), (3,3), (3,4), (4,4), (4,5)]:
        for _ in range(12):
            rows = [[int(i == j) for j in range(r)] for i in range(r)]
            rows += [[rng.randrange(-3, 4) for _ in range(r)] for _ in range(s)]
            check(rows)
            total += 1
    print(total, "additional integer frames passed")
