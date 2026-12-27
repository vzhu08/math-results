"""Exact checks for the orbit-cycle flag construction, Python 3.7+."""
from itertools import product
from math import gcd


def abelian_tables(p, ranks):
    """Return the group tables in flag order, with the last cyclic factor slowest."""
    sizes = [p**k for k in ranks]
    d = 1
    for size in sizes:
        d *= size

    def digits(x):
        values = []
        for k in ranks:
            v = 0
            for _ in range(k):  # reverse each factor's base-p digits
                v = p * v + x % p
                x //= p
            values.append(v)
        return tuple(values)

    coords = list(map(digits, range(d)))
    enc = {v: x for x, v in enumerate(coords)}

    def combine(x, y, sign):
        return enc[tuple((s + sign*t) % m
                         for s, t, m in zip(coords[x], coords[y], sizes))]

    add = [[combine(x, y, 1) for y in range(d)] for x in range(d)]
    sub = [[combine(x, y, -1) for y in range(d)] for x in range(d)]
    generators = [enc[tuple(int(i == j) for j in range(len(sizes)))]
                  for i in range(len(sizes))]
    return add, sub, generators, coords


def check(p, ranks):
    """Construct a complete equivariant permutation, including the unused loops."""
    assert p in (2, 3, 5) and 1 <= min(ranks) <= max(ranks) == ranks[-1]
    add, sub, generators, coords = abelian_tables(p, ranks)
    d = len(coords)
    b = d // p**ranks[-1]
    g = generators[-1]
    h = [gcd(i, b) for i in range(b)]
    G = range(d)

    def rep(i, x):
        return x - x % h[i]

    def potential(i, w):
        def value(u):
            x = sub[u][w]
            k = coords[x][-1]
            return d - 1 - b*k + i - d * (k == 0 and x % b < i)
        return tuple(map(value, G))

    def route(i, w, a, x):
        k = h[i]
        j, nxt = rep(i, sub[x][w]) // k, (i+1) % b
        s = sub[x][k*j]
        assert rep(i, s) == w
        block = (a % k) * (d // k) + j
        if a < k:
            t = add[s][g] if nxt == 0 else s
            return nxt, rep(nxt, t), block, add[s][i]
        forbidden = sub[b-1][g] if i == 0 else i-1
        row = a // k - 1
        row += row >= forbidden // k
        return i, w, block, add[s][k*row]

    states = [(i, w) for i, k in enumerate(h) for w in range(0, d, k)]
    assert len(states)*(p+1)*b == d*(p*b*b+1)
    V = {(i, w): potential(i, w) for i, w in states}
    for i, x in product(range(b), G):
        assert V[i, rep(i, x)] == potential(i, x)
    seen, moves = set(), set()
    for (i, w), a, x in product(states, G, G):
        out = route(i, w, a, x)
        assert out not in seen
        seen.add(out)
        y, t, r, u = out
        assert (y, t) in V and r in G and u in G
        if a < h[i]:
            moves.add((i, w, y, t, u))
        else:
            assert (y, t) == (i, w)
        for z in generators:
            image = route(i, rep(i, add[z][w]), a, add[z][x])
            assert image == (y, rep(y, add[z][t]), r, add[z][u])

    assert len(seen) == d*d*len(states)
    assert len(moves) == d*b
    for i, w, y, t, u in moves:
        assert all(V[y, t][a]-V[i, w][a] == 1-d*(a == u) for a in G)
        for e in (3*d, 3*d+1, 4*d+2):
            rho = ((d-1)*e + 3*d - 1) // (3*d)
            # Check the integral potential at concentrated and diffuse tables.
            for values in ([e] + [0]*(d-1), [1]*(d-1) + [e-d+1]):
                def q(v):
                    return sum(x*y for x, y in zip(v, values)) // d
                assert q(V[y, t]) - q(V[i, w]) >= e - 3*rho - values[u]
    print(p, ranks, "degree", d, "width", len(states), "slots", len(seen))
    return len(seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    # Natural order in a cyclic group of order four fails for the two-element
    # prefix. The subgroup is {0, 2}, which becomes an aligned block after reversal.
    assert {(x+2) % 4 for x in range(2)} != set(range(2))
    assert {v[0] for v in abelian_tables(2, (2, 2))[3][:2]} == {0, 2}
    cases = [(2, (3,)), (2, (1, 1)), (2, (1, 1, 1)), (2, (1, 1, 1, 1)),
             (2, (2, 2)), (2, (1, 2, 2)), (2, (2, 3)),
             (3, (1, 1)), (3, (1, 1, 1)), (5, (1, 1))]
    print("Total slots", sum(check(*case) for case in cases))
