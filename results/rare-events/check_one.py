"""Exact finite checks for directed thinning and the simple one-hit bound."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def prod(xs):
    y = 1
    for x in xs:
        y *= x
    return y


def events(n):
    points = range(1 << n)
    for mask in range(1, 1 << len(points)):
        a = frozenset(x for x in points if mask >> x & 1)
        if 0 not in a and all(x | (1 << j) in a for x in a for j in range(n)):
            yield a


def logs(q):
    """Enclose log(q) for q >= 1 by a rational series after binary scaling."""
    assert q >= 1
    def small(v):
        z = (v - 1) / (v + 1)
        lo = sum(2 * z ** (2*k+1) / (2*k+1) for k in range(12))
        return lo, lo + 2 * z ** 25 / (25 * (1-z*z))
    m = 0
    while q > 2:
        q /= 2
        m += 1
    return tuple(x + m*y for x, y in zip(small(q), small(F(2))))


def audit(root):
    n = len(root)
    p = [x*x for x in root]
    # Y is obtained from X by retaining bit j with probability root[j].
    pairs = {}
    for state in product(range(3), repeat=n):
        x = sum(1 << j for j, v in enumerate(state) if v)
        y = sum(1 << j for j, v in enumerate(state) if v == 2)
        pairs[x, y] = prod((1-a, a*(1-b), a*b)[v]
                           for v, a, b in zip(state, p, root))
    point = range(1 << n)
    mu = {x: sum(w for (u, v), w in pairs.items() if u == x) for x in point}
    assert sum(mu.values()) == 1
    inc = list(events(n))
    mass = {a: sum(mu[x] for x in a) for a in inc}
    rate = {a: logs(1 / mass[a])[0] for a in inc}
    weight = [q * logs(1 / q)[1] / (1-q) for q in p]
    thin = trials = 0
    for a in inc:
        for b in inc + [set()]:
            lhs = sum(w for (x, y), w in pairs.items() if y in a and x not in b)
            old = sum(mu[x] for x in a-b)
            assert lhs*lhs <= mass[a]*old*old
            thin += 1
    for aa in combinations_with_replacement(inc, 3):
        empty = set(point).difference(*aa)
        d = sum(mu[x] for x in empty)
        cost = 0
        for i, a in enumerate(aa):
            s = sum(mu[x] for x in a.difference(*(aa[:i] + aa[i+1:])))
            w = max(sum(weight[j] for j in range(n) if x | (1 << j) in a)
                    for x in empty)
            cost += s * rate[a] / (rate[a] + w)
        assert cost <= d * logs(1 / d)[0]
        trials += 1
    return thin, trials


if __name__ == "__main__":
    counts = [audit(r) for r in [(F(1, 2),)*3,
                                (F(1, 3), F(2, 3), F(3, 4)),
                                (F(2, 5), F(4, 5), F(9, 10))]]
    print("directed tests, three-label tests", tuple(map(sum, zip(*counts))))
    # Three edge events on a triangle at bias 9/10.
    d = F(28, 1000)
    drop = d + F(81, 1000)
    assert drop**3 > d**2
