"""Small deterministic checks of match.py. Run without -O."""
import itertools as it
import random

from match import align, anchored, complete, overlap, stars, trials


def matrix(n, bits):
    g = [bytearray(n) for _ in range(n)]
    for (i, j), edge in zip(it.combinations(range(n), 2), bits):
        g[i][j] = g[j][i] = edge
    return g


def exhaustive():
    count = 0
    for n in range(1, 5):
        graphs = [matrix(n, bits) for bits in it.product((0, 1), repeat=n*(n-1)//2)]
        for x, y in it.product(graphs, repeat=2):
            orders = list(trials(x, y))
            assert all(sorted(o) == list(range(n)) for o in orders)
            best = align(x, y)
            assert overlap(x, y, best) == max(overlap(x, y, p) for p in orders)
            assert overlap(x, y, best) >= overlap(x, y, range(n))
            count += 1
    print("Entire algorithm on ordered graph pairs", count)


def check_trial(x, y, m, counts):
    n, t = len(x), len(counts)
    w, r = (n - m) // t, sum(counts)
    assert w >= 1 and m >= r >= 1
    pools = [range(j*m//r, (j+1)*m//r) for j in range(r)]
    visits = []

    def valid(i, a, b):
        first = sum(counts[:i])
        return all(any(x[a][c] and y[b][c] for c in pool)
                   for pool in pools[first:first+counts[i]])

    def observe(pairs, live):
        # Independently rebuild all reachable pair sets from the matrices.
        assert len(pairs) == m + len(visits) * t
        assert pairs[:m] == [(a, a) for a in range(m)]
        assert sorted(complete(n, pairs)) == list(range(n))
        if visits:
            for i, (a, b) in enumerate(pairs[-t:]):
                assert (a-m)//w == (b-m)//w == i and valid(i, a, b)
                if i:
                    c, d = pairs[-t+i-1]
                    assert x[c][a] and y[d][b]
        used = {a for a, _ in pairs}
        taken = {b for _, b in pairs}
        prev = set()
        for i in range(t):
            block = range(m+i*w, m+(i+1)*w)
            reachable = {(a, b) for a in block for b in block
                         if a not in used and b not in taken and valid(i, a, b)
                         and (not i or any(x[c][a] and y[d][b] for c, d in prev))}
            for u, a in enumerate(block):
                for v, b in enumerate(block):
                    assert bool(live[(i*w+u)*w+v]) == ((a, b) in reachable)
            prev = reachable
        visits.append(len(prev))

    result = anchored(x, y, m, counts, n**5, observe)
    assert result is not None and visits[-1] == 0 and all(visits[:-1])
    return len(visits), len(visits)-1


def caps():
    n = 16
    g = matrix(n, it.repeat(1))
    assert stars(g, g, 4, 0) is None
    assert anchored(g, g, 4, [1, 0, 1], 0) is None
    assert anchored(g, g, 4, [1, 0, 1], 2*4**3) is None
    assert check_trial(g, g, 4, [1, 0, 1]) == (5, 4)
    # One marking hit and one attempted transition to an ineligible pair.
    a = matrix(4, [0, 1, 0, 0, 0, 1])
    assert anchored(a, a, 2, [1, 1], 1) is None
    assert anchored(a, a, 2, [1, 1], 2) == [(0, 0), (1, 1)]
    assert stars(a, a, 2, 0) is None
    assert stars(a, a, 2, 1) == [(0, 0), (1, 1), (2, 2), (3, 3)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    exhaustive()
    caps()
    rng = random.Random(22107823)
    rounds = steps = 0
    for k in range(600):
        t = rng.randrange(2, 8)
        u, v = rng.randrange(1, 8), rng.randrange(1, 7)
        R = [(u*i+v-1)//v for i in range(t+1)]
        a = [b-c for b, c in zip(R[1:], R)]
        m = R[-1] + rng.randrange(1, 9)
        n = m + t*rng.randrange(2, 9) + rng.randrange(t)
        p = (0.15, 0.4, 0.65, 0.85, 1.0)[k % 5]
        x, y = [matrix(n, (rng.random() < p for _ in range(n*n))) for _ in range(2)]
        seen, picked = check_trial(x, y, m, a)
        rounds += seen
        steps += picked
    print("600 layered trials, reachability checks", rounds, "paths removed", steps)
