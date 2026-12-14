"""Exact arithmetic checks for STOPPED.md and RARE.md. Python 3.12."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def stopped():
    tests = 0
    for h, k in [(1, 3), (1, 2), (2, 3), (3, 4), (9, 10)]:
        rho = F(h, k)**2
        gamma = 1-rho
        v = F(k, h)-1
        q = F(1, 4)
        for d in range(1, 8):
            u = v-v*v/(gamma*(1+v))
            assert v/(1+v) == gamma*u + rho*v
            assert u >= gamma*q
            a, b = F(3, 7), F(-d, 5)
            assert (b-a)**2 + v*a*a - v*b*b/(1+v) == (b-(1+v)*a)**2/(1+v)
            assert rho*(1+v)**2 <= 1
            v, q = u, q*(1-q)
            tests += 1
    return tests


def runs(w):
    return sum(x != 0 and (i == 0 or w[i-1] == 0) for i, x in enumerate(w))


def layers(n, q):
    # Rare block q is symmetric with reversible weights 1. All listed rates
    # have been multiplied by 6. Leading weights of words of a given length
    # therefore use only integers, with the same divisor on both sides.
    d = len(q)
    kappa = [6-sum(row) for row in q]
    rate = [[6]+kappa] + [[b]+list(row) for b, row in zip(kappa, q)]
    assert all(sum(row) == 6 for row in rate[1:])
    assert all(list(r) == list(s) for r, s in zip(q, zip(*q)))

    def words(k):
        for w in product(range(d+1), repeat=k):
            z = 1
            for i, j in zip(w, w[1:]):
                z *= rate[i][j]
            if z:
                yield w, z

    def counts(w):
        return tuple(w.count(i) for i in range(1, d+1))

    order = {}
    mass = defaultdict(int)
    for w, z in words(n):
        key = counts(w)
        r = runs(w)
        order[key] = min(order.get(key, n+1), r)
        mass[r, key] += z
    left, right = defaultdict(int), defaultdict(int)
    energy, exposed = defaultdict(int), defaultdict(int)
    total = 0
    for w, z in words(n+1):
        a, b = counts(w[:-1]), counts(w[1:])
        r = runs(w)
        assert r >= max(order[a], order[b])
        if order[a] == r:
            left[r, a] += z
        if order[b] == r:
            right[r, b] += z
        # Use independent basis coefficients for all counts. A missing
        # vertex maps to zero when it belongs to a lower order.
        if r and (order[a] == r or order[b] == r):
            pair = tuple(sorted([a if order[a] == r else (),
                                 b if order[b] == r else ()]))
            if pair[0] != pair[1]:
                energy[r, pair] += z
                if w[-1]:
                    exposed[r, pair] += z*(1 if w[0] else 2)
                total += 1
    # 6 arises because the second moment was computed on one fewer edge.
    assert all(6*mass[r, a] == left[r, a] == right[r, a] for a, r in order.items())
    assert energy == exposed
    return len(order), max(order.values()), total


if __name__ == "__main__":
    print("Bellman tests", stopped())
    for block in [((2, 0), (0, 3)), ((0, 2, 0), (2, 0, 2), (0, 2, 0)),
                  ((3, 1, 0), (1, 3, 1), (0, 1, 3))]:
        data = [layers(n, block) for n in range(1, 8)]
        print("counts, maximum order, active words",
              sum(a for a, _, _ in data), max(b for _, b, _ in data),
              sum(c for _, _, c in data))
