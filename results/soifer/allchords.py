"""Exact outer test. Requires the z3-solver package."""

from itertools import permutations
from soifer import Q, det, sub, edges, twice, solve_line
import z3 as Z


def rat(a):
    return Z.Q(a.numerator, a.denominator)


def query(p, j):
    """Force E and C into open sides 0,j. Strict convexity, CCW order."""
    i = 0
    assert 0 < j < len(p)
    p = [tuple(map(Q, t)) for t in p]
    side = list(edges(p))
    n = len(p)
    v = [sub(b, a) for a, b in side]
    g = [[det(v[k], sub(x, p[k])) for x in p] for k in range(n)]
    assert all(
        g[k][l] > 0 for k in range(n) for l in range(n) if l not in (k, (k + 1) % n)
    )
    h = twice(p) / 4
    u, w, s = Z.Reals("u w s")
    q = Z.SolverFor("QF_NRA")
    q.add(u > 0, u < 1, w > 0, w < 1, s > 1, s < 2, s * s - s > 1)

    # The cap to the left of EC has doubled normalized area in (1,3-s).
    # Its boundary runs from E to C and back along the original polygon.
    def edge_point(k, t):
        return tuple(rat(x) + t * rat(y) for x, y in zip(p[k], v[k]))

    E, C = edge_point(i, u), edge_point(j, w)
    cross = [det(sub(C, E), sub(tuple(map(rat, x)), E)) for x in p]
    Y = rat(h)
    q.add(Z.Or([t > Y for t in cross]), Z.Or([t < -s * Y for t in cross]))
    chain = [E, C] + [tuple(map(rat, p[k % n])) for k in range(j + 1, i + n + 1)]
    cap = Z.simplify(sum(det(x, y) for x, y in edges(chain)))
    q.add(cap > Y, cap < (3 - s) * Y)

    def at(k, r, t):
        return rat(g[k][r]) + t * rat(g[k][(r + 1) % n] - g[k][r])

    I = [at(k, i, u) for k in range(n)]
    D = [Z.simplify(at(k, j, w) - I[k]) for k in range(n)]
    for d in D:
        q.add(d != 0)
    q.add(D[i] > 0, D[j] < 0)
    for k in range(n):
        for l in range(n):
            P = D[k] * D[l]
            K = rat(h * det(v[k], v[l]))
            N = I[k] * D[l] - I[l] * D[k]
            if l != k:
                q.add(Z.Or(D[k] < 0, D[l] > 0, Z.And(N < K, s * N + s * s * K < P)))
            B = s * I[k] * D[l] + s * s * (I[l] * D[k] + K)
            q.add(Z.Or(D[k] > 0, D[l] > 0, B + (s + 1) * P < 0))
            q.add(Z.Or(D[k] < 0, D[l] < 0, B + (s * s - 1) * P > 0))
    return q, u, w, s


def solve(p, timeout_ms=0, verbose=False):
    """Return (i,j,E,C,certified points), ("unknown",pairs), or None for S=5.
    Input must be rational, counterclockwise, with redundant points removed.
    A positive timeout applies separately to each pair of edges.
    """
    pairs = permutations(range(len(p)), 2)
    misses = []
    for i, j in pairs:
        q, u, w, s = query(p[i:] + p[:i], (j - i) % len(p))
        if timeout_ms:
            q.set(timeout=timeout_ms)
        result = q.check()
        if verbose:
            print(i, j, result, flush=True)
        if result == Z.unknown:
            misses.append((i, j))
        if result == Z.sat:
            model = q.model()

            def pt(k, t, precision):
                a, b = p[k], p[(k + 1) % len(p)]
                f = model[t]
                if Z.is_algebraic_value(f):
                    f = f.approx(precision)
                f = f.as_fraction()
                return tuple(x + f * (y - x) for x, y in zip(a, b))

            precision = 8
            while True:
                E, C = pt(i, u, precision), pt(j, w, precision)
                U = sub(C, E)
                z = solve_line(p, U, det(U, E))
                if z is not None:
                    return i, j, E, C, z
                if Z.is_rational_value(model[u]) and Z.is_rational_value(model[w]):
                    raise AssertionError("Reconstruction failed on an exact sample")
                precision *= 2
    if misses:
        return "unknown", misses
    return None
