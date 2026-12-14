"""Exact checks for the large-coefficient square sieve and Pell reduction."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt


def frequency_count(c, d, k, primes):
    # Count each surviving small representative by the two methods in TAIL.
    limit = max(primes)**2//(2*k)
    assert limit < min(primes)
    total, packed = 0, 0
    for p, r in combinations(primes, 2):
        q = p*r
        freq = {}
        for j in range(q):
            if gcd(j, q) != 1:
                continue
            h = tuple((u*j + q//2) % q - q//2 for u in (c, d))
            if max(map(abs, h)) <= q//(2*k):
                assert h != (0, 0) and h not in freq
                assert (c*h[1]-d*h[0]) % q == 0
                freq[h] = j
        total += 2*len(freq)
    dirs = {p: set() for p in primes}
    for x in range(-limit, limit+1):
        for y in range(-limit, limit+1):
            g = gcd(x, y)
            if not g:
                continue
            det = c*y - d*x
            ps = [p for p in primes if det % p == 0]
            packed += len(ps)*(len(ps)-1)
            for p in ps:
                assert det//g % p == 0
                dirs[p].add((x//g, y//g))
    for p, points in dirs.items():
        for (x, y), (u, v) in combinations(points, 2):
            assert ((x, y) == (-u, -v) if x*v == y*u else abs(x*v-y*u) >= p)
    assert total <= packed
    return total


def pell(a):
    x = isqrt(5*a**4)
    x += (x-a) % 2
    b = (x+3*a*a)//2
    n = abs(a**4-3*a*a*b+b*b)
    assert a**3 > n > 0 and abs(x*x-5*a**4) == 4*n
    c, d, m, r, s = 0, 1, 0, x, a*a
    # Compare r + s sqrt(5) to sqrt(n) using exact sign tests.
    def large(u, v):
        w, t = u*u + 5*v*v - n, 2*u*v
        return (w >= 0 or 5*t*t >= w*w) if t >= 0 else (w >= 0 and w*w >= 5*t*t)
    while large(9*r-20*s, 9*s-4*r):
        r, s = 9*r-20*s, 9*s-4*r
        c, d, m = 9*c+4*d, 20*c+9*d, m+1
    assert large(r, s) and max(r*r, s*s) <= 144*n
    assert d*d-5*c*c == 1 and a*a == c*r+d*s and x == d*r+5*c*s
    return m


if __name__ == "__main__":
    hits = 0
    for k in (50, 61):
        for c in range(51, 88):
            for d in range(52, 89):
                if gcd(c, d) == 1:
                    hits += frequency_count(c, d, k, (29, 31, 37, 41, 43))
    assert hits > 0
    exps = Counter(pell(a) for a in [*range(3, 2000), 10**50, 10**500])
    print("Ordered nonzero frequencies, Pell tests, maximum exponent:",
          hits, sum(exps.values()), max(exps))
