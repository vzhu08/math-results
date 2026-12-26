"""Exact one-step checks for the unit ball inverse BFGS update."""
from fractions import Fraction as Q
from random import Random


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), Q(0))


def mv(A, x):
    return [dot(row, x) for row in A]


def times_transpose(A, B):
    return [[dot(row, col) for col in B] for row in A]


def positive(A):
    """Eliminate by exact symmetric Schur complements."""
    while A:
        assert A == list(map(list, zip(*A)))
        assert A[0][0] > 0
        A = [[x-row[0]*u/A[0][0] for x, u in zip(row[1:], A[0][1:])]
             for row in A[1:]]


def sample(n, rng):
    """A rational unit vector by inverse stereographic projection."""
    x = [Q(rng.randrange(-5, 6), 7) for _ in range(n-1)]
    b = dot(x, x)
    return [(1-b)/(1+b)] + [2*t/(1+b) for t in x]


def check(n, k, rng):
    I = range(n)
    g = sample(n, rng)
    v = sample(n, rng)
    if k == 0 or dot(g, v) == 0:
        v = g
    if dot(g, v) > 0:
        v = [-x for x in v]
    a = -dot(g, v)
    t = Q(k+1, 17)
    assert dot(g, g) == dot(v, v) == 1 and 0 < a <= 1
    # Realize Hg = -tv with an arbitrary positive form on g-perp.
    P = [[int(i == j)-g[i]*g[j] for j in I] for i in I]
    D = [Q(rng.randrange(1, 30), 11) for _ in I]
    H = [[sum(P[i][l]*D[l]*P[l][j] for l in I)+t*v[i]*v[j]/a
          for j in I] for i in I]
    assert all(isinstance(z, Q) for row in H for z in row)
    positive(H)
    s = [-x for x in mv(H, g)]
    assert dot(s, s) == t*t and [x/t for x in s] == v
    y = [v[i]-g[i] for i in I]
    d = dot(s, y)
    assert d == t*(1+a)
    V = [[int(i == j)-s[i]*y[j]/d for j in I] for i in I]
    M = times_transpose(times_transpose(V, H), V)
    A = [[M[i][j]+s[i]*s[j]/d for j in I] for i in I]
    positive(A)
    assert mv(A, y) == s
    drop = sum(H[i][i]-A[i][i] for i in I)
    u = [g[i]+v[i] for i in I]
    assert (1+a)**2 * (2*drop-t) == (
        2*(1+2*a)*dot(u, mv(H, u)) + t*(1-a)*(1+5*a))
    assert 2*drop >= t and (2*drop == t) == (a == 1)
    return a == 1


if __name__ == "__main__":
    rng = Random(16453)
    tests = [check(n, k, rng) for n in (1, 2, 3, 4, 6, 8) for k in range(20)]
    print(len(tests), "exact updates,", sum(tests), "equality cases")
