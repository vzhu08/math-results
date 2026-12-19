"""Check both classifications by exact residue enumeration, using Simpson's bound."""
from itertools import product
from math import gcd


def prime(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return n >= 2


def candidates():
    # Simpson's inequality gives C <= 11. Each period is even.
    for a, b, c, d, e in product(range(1, 12), range(6), range(3), range(2), range(2)):
        cost = a + 2*b + 4*c + 6*d + 10*e
        if cost > 11:
            continue
        n = 2**a * 3**b * 5**c * 7**d * 11**e
        pool = [m for m in range(2, n + 1, 2) if n % m == 0 and prime(m + 1)]
        if len(pool) > cost:
            yield n, pool, cost


def size(mask):
    return bin(mask).count("1")


def enumerate_covers(n, order, fixed):
    """Each congruence must add a point. Prune by maximum possible new coverage."""
    bins = []
    for m in order:
        assert n % m == 0
        choices = [fixed[m]] if m in fixed else range(m)
        bins.append([(r, sum(1 << x for x in range(r, n, m))) for r in choices])

    def search(i, free, residues):
        if i == len(order):
            if not free:
                yield residues
            return
        if size(free) > sum(max(size(free & mask) for _, mask in b) for b in bins[i:]):
            return
        for r, mask in bins[i]:
            if free & mask:
                yield from search(i + 1, free & ~mask, residues + (r,))

    return set(search(0, (1 << n) - 1, ()))


def classify(n, order, fixed):
    # A translation fixes the chosen residues simultaneously. The chosen
    # moduli are coprime. Every other representative uses a multiple of step.
    step = 1
    for m, r in fixed.items():
        assert r == 0 and gcd(m, step) == 1
        step *= m
    rows = enumerate_covers(n, order, fixed)
    translations, affine = set(), set()
    for row in rows:
        def image(a, b):
            return tuple((a*r + b) % m for r, m in zip(row, order))

        assert all(any(x % m == r for r, m in zip(row, order)) for x in range(n))
        least = min(image(1, b) for b in range(0, n, step))
        translations.add(least)
        if row == least:
            affine.add(min(image(a, b) for a in range(n) if gcd(a, n) == 1
                           for b in range(0, n, step)))
    return len(rows) * step, len(translations), len(affine)


if __name__ == "__main__":
    # Below 360 no common multiple has eleven admissible divisors.
    best = max(sum(n % m == 0 and prime(m + 1) for m in range(2, n + 1, 2))
               for n in range(2, 360, 2))
    assert best == 10
    print("maximum pool size below period 360", best)
    pools = {}
    for n, pool, cost in sorted(candidates()):
        print(n, "cost", cost, "pool", pool)
        assert len(pool) == cost + 1
        pools[n] = pool
    assert set(pools) == {360, 576, 1152}
    assert pools[1152] == pools[576] + [1152]
    assert all(576 % m == 0 for m in pools[1152][:-1])
    # At 1152 the last congruence would be redundant by translation by 576.
    for n, order, fixed, expected in [
        (576, [576, 2, 4, 6, 12, 18, 36, 72, 16, 96, 192], {576: 0}, (2304, 4, 2)),
        (360, [2, 4, 6, 10, 12, 18, 36, 72, 30, 40, 60, 180], {}, (34560, 96, 12)),
    ]:
        assert sorted(order) == pools[n]
        if n == 360:
            # Fix 2 at the even class, and parametrize the odd slice by 2t+1.
            mods = [m // 2 for m in order[1:]]
            total, trans, aff = classify(180, mods, {2: 0, 3: 0, 5: 0})
            counts = (2 * total, trans, aff)
        else:
            counts = classify(n, order, fixed)
        print(n, "covers, translation classes, affine classes", counts)
        assert counts == expected
