"""Exact small checks for the two-pass Poisson criterion. Python 3.7+."""
from fractions import Fraction as Q
from itertools import combinations, product
from functools import reduce
from operator import mul
from random import Random


def prod(items):
    return reduce(mul, items, Q(1))


def span(rows):
    """Binary row space, represented by bit masks."""
    values = {0}
    for row in rows:
        values |= {a ^ row for a in values}
    return frozenset(values)


def mixed():
    rng = Random(1554)
    p = [Q(1, 7), Q(1, 2), Q(6, 7)]
    points = [(b, x, prod(t if y else 1 - t for t, y in zip(p, b)) / 16)
              for b in product(range(2), repeat=3) for x in range(16)]
    # Include both matchings 12|34 and 13|24. Their common condition
    # has rank one, even though they share no equality pair.
    spaces = {span([i]) for i in range(16)}
    spaces.update([span([3, 12]), span([5, 10]), span([1, 2, 4])])
    events = [(g, h) for g in range(8) for h in sorted(spaces, key=sorted)
              if g or len(h) > 1]

    def probability(e):
        g, h = e
        return prod(t for i, t in enumerate(p) if g >> i & 1) / len(h)

    def hit(e, b, x):
        g, h = e
        return (all(b[i] for i in range(3) if g >> i & 1)
                and all(bin(x & v).count("1") % 2 == 0 for v in h))

    def project(e, z):
        g, h = e
        return g & z, frozenset(v for v in h if (v << 3) & ~z == 0)

    q = {e: probability(e) for e in events}
    samples = {e: {j for j, (b, x, _) in enumerate(points) if hit(e, b, x)}
               for e in events}

    def mass(indices):
        return sum(points[j][2] for j in indices)

    pairs = 0
    for e, f in combinations(events, 2):
        common = e[0] & f[0], e[1] & f[1]
        assert mass(samples[e] & samples[f]) * probability(common) == q[e] * q[f]
        pairs += 1
    for e in events:
        assert mass(samples[e]) == q[e]

    for _ in range(1200):
        z = rng.randrange(128)
        e = rng.choice(events)
        base = rng.randrange(128)
        cell = {j for j in range(128) if j & z == base & z}
        # Product order uses the first gate as the high bit. Convert the mask.
        mask = ((z & 15) << 3) | int(f"{z >> 4:03b}"[::-1], 2)
        proj = project(e, mask)
        expected = q[e] / probability(proj) if hit(proj, *points[base][:2]) else 0
        assert mass(cell & samples[e]) == expected * mass(cell)

    def scan(incoming):
        keep, reject = [], []
        for e in incoming:
            score = sum(mass(samples[e] & samples[f]) / q[e] - q[f] for f in keep)
            (keep if score <= 1 else reject).append(e)
        return keep, reject

    def intensity(items):
        return sum((q[e] for e in items), Q(0))

    def covariance(items):
        return 2 * sum(mass(samples[e] & samples[f]) - q[e] * q[f]
                       for e, f in combinations(items, 2))

    for _ in range(96):
        order = rng.choices(events, k=rng.randrange(4, 32))
        history = []
        for _ in range(4):
            part, rest = scan(order)
            m = intensity(part)
            assert covariance(part) <= 2 * m
            assert m / (m + 3) <= mass(set().union(*(samples[e] for e in order)))
            if history:
                assert covariance(history + part) >= covariance(history) + 2 * m
            history += part
            order = rest
    print(len(events), "events,", pairs, "pairs, 1200 projections, 384 passes")


def coefficients():
    rng = Random(20261219)
    for n in range(20):
        for _ in range(25):
            u = [Q(rng.randrange(-20, 21), rng.randrange(1, 11)) for j in range(n + 1)]
            a = Q(rng.randrange(20), rng.randrange(1, 11))
            d = sum((j + 1)**2 * abs((j + 1) * u[j + 1] - a * u[j]) for j in range(n))
            tails = sum(k**2 * abs(sum(u[k:])) for k in range(n + 1))
            assert tails <= 2 * d + 2 * a * (8 * a + 1)**2 * sum(map(abs, u))
    print("500 signed recurrence tests")


def obstructions():
    cases = 0
    for n in [2, 3, 5]:
        for r in range(2, 7):
            for s in range(1, r):
                cores, petals = n**(s - 1), n**(r - s + 1)
                q = Q(1, n)**r
                assert cores * petals * q == 1
                assert cores * Q(1, n)**s == Q(1, n)
                assert petals * q * n**s == n
                assert all(petals * q * n**j <= 1 for j in range(1, s))
                assert all(q * n**j <= 1 for j in range(1, r + 1))
                cases += 1
    print(cases, "proper codegree obstructions")


if __name__ == "__main__":
    mixed()
    coefficients()
    obstructions()
