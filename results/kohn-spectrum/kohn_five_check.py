"""Check primitive poles of three distinct weights at small admissible orders."""

from itertools import combinations, count
from math import gcd


def primitive_root(n):
    for j in count(20):
        p = j * n + 1
        if all(p % d for d in range(2, int(p**0.5) + 1)):
            for a in range(2, p):
                z = pow(a, j, p)
                if all(pow(z, n // d, p) != 1 for d in range(2, n + 1) if n % d == 0):
                    return p, z


def check(n):
    assert n % 8 == 0 and n > 8
    p, z = primitive_root(n)
    units = [a for a in range(n) if gcd(a, n) == 1]
    inv = {a: pow(a, len(units) - 1, n) for a in units}
    factors = [0] + [pow(1 - pow(z, a, p), p - 2, p) for a in range(1, n)]
    hidden = {n // 4 - 1, 3 * n // 4 - 1}
    seen = {}
    tested = ties = 0
    for a, b in combinations(units[1:], 2):
        t = (1, a, b)
        anchored = [tuple(sorted(i * inv[j] % n for i in t)) for j in t]
        if min(anchored) != t:
            continue
        tested += 1
        row = {}
        for _, r, s in anchored:
            for v, w in ((r, s), (s, r)):
                row[v] = (row.get(v, 0) + factors[(w-1) % n] * factors[(v-w) % n]) % p
        assert row.get(n // 2 + 1, 0) == 0
        key = tuple(sorted((v, value) for v, value in row.items() if v not in hidden and value))
        rest = tuple(row.get(v, 0) for v in sorted(hidden))
        if key in seen:
            ties += 1
            assert seen[key][0] == rest, (n, t, seen[key][1], p)
        else:
            seen[key] = rest, t
    return tested, ties


if __name__ == "__main__":
    results = [check(n) for n in range(16, 401, 8)]
    print("Orders, triples, repeated rows", len(results), *map(sum, zip(*results)))
