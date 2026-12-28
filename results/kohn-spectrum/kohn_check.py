"""Exact finite diagnostics for the Kohn multiplicity and divisor arguments."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, count
from math import gcd


def divisors(n):
    return [a for a in range(1, n + 1) if n % a == 0]


@lru_cache(None)
def ramanujan(d, a):
    # Sum over all roots of exact order d, by partitioning the d-th roots.
    return (d if a % d == 0 else 0) - sum(
        ramanujan(e, a % e) for e in divisors(d)[:-1]
    )


def prime_lists(k, degree):
    slots = {a: degree + 2 for a in range(k) if gcd(k, a) == 1}
    primes = []
    for p in count(2):
        if slots.get(p % k) and all(p % d for d in range(2, int(p**0.5) + 1)):
            primes.append(p)
            slots[p % k] -= 1
            if not any(slots.values()):
                return primes


def bounded_tests(k, degree):
    primes = prime_lists(k, degree)
    smooth = divisors(k**2)
    for i in (1, 2):
        for extra in combinations(primes, i):
            for m in smooth:
                pairs = [(a, m // a) for a in divisors(m)]
                for p in extra:
                    pairs = [(a*p, b) for a, b in pairs] + [(a, b*p) for a, b in pairs]
                yield pairs


def inversion(k, degree):
    # For each d, phi(d) consecutive Ramanujan translates are a basis by
    # Vandermonde. Symmetric tensors can be tested in one order, by symmetry.
    columns = []
    for d in divisors(k):
        width = sum(gcd(a, d) == 1 for a in range(d))
        labels = [(i, r) for i in range(width) for r in range(degree + 1)]
        columns.extend((d, x, y) for x, y in combinations_with_replacement(labels, 2))

    prime = 1009
    rows = {}

    @lru_cache(None)
    def value(d, x, a):
        i, r = x
        return ramanujan(d, (a - i) % d) * pow(a, r, prime) % prime

    for pairs in bounded_tests(k, degree):
        row = [sum(value(d, x, a) * value(d, y, b) for a, b in pairs) % prime
               for d, x, y in columns]
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in rows:
                v = pow(row[i], prime - 2, prime)
                rows[i] = [z * v % prime for z in row]
                break
            v = row[i]
            row = [(z - v * w) % prime for z, w in zip(row, rows[i])]
        if len(rows) == len(columns):
            break
    assert len(rows) == len(columns), (k, degree, len(rows), len(columns))
    return len(rows)


def cyclic(order_limit):
    # Compute multiplicities from the actual invariant congruence.
    facts = [[(a, n // a) for a in divisors(n)] for n in range(1, 2*order_limit + 1)]
    seen = {}
    for k in range(1, order_limit + 1):
        for t in range(k):
            if gcd(t, k) != 1:
                continue
            # Precompute the residue classes meeting (1-t)j = b-t(a-1).
            roots = [[] for _ in range(k)]
            for i in range(k):
                roots[(1-t)*i % k].append(i)
            key = tuple(sum((a+b+k-1-i) // k for a, b in pairs
                            for i in roots[(b-t*(a-1)) % k]) for pairs in facts)
            inv = next(s for s in range(k) if (s*t-1) % k == 0)
            orbit = k, min(t, inv)
            assert seen.setdefault(key, orbit) == orbit
            d = gcd(k, t - 1)
            if d < k and (2*t + 2) % (2*k) == k:
                assert k % 4 == 0 and k >= 8 and t == k//2 - 1 and d in (2, 4)
    return len(seen)


if __name__ == "__main__":
    for k, degree in [(1, 3), (2, 3), (4, 2), (6, 2), (8, 1), (9, 1), (12, 1),
                      (15, 0), (20, 0), (24, 0), (30, 0)]:
        print(k, degree, inversion(k, degree))
    print("Cyclic classes", cyclic(120))
