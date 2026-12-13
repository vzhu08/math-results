"""Second implementation of the size bound. Run with python3 replay.py."""
from math import gcd, isqrt, prod
from functools import lru_cache
from pathlib import Path
from bisect import bisect_left

if not __debug__:
    raise SystemExit("Assertions must be enabled")
root = Path(__file__).resolve().parent
limit = 10**100
small = [p for p in range(3, 250001, 2)
         if all(p % i for i in range(3, isqrt(p)+1, 2))]
certified = set([2]+small)
for line in (root/'primes.txt').read_text().splitlines():
    n, g, *fac = map(int, line.split())
    assert set(fac) <= certified and n > 2 and pow(g, n-1, n) == 1
    order = n-1
    for p in fac:
        assert order % p == 0 and pow(g, (n-1)//p, n) != 1
        while order % p == 0:
            order //= p
    assert order == 1
    certified.add(n)
choices = dict(tuple(map(int, row.split())) for row in
               (root/'factors.txt').read_text().splitlines())
table = []
for p in small:
    v = p
    while v <= 250000:
        table.append((v, p))
        v *= p
table.sort()
trial = [p for p in small if p < 1700]


@lru_cache(maxsize=None)
def choose(d):
    z, alt = d, 0
    for p in trial:
        if z % p == 0:
            alt = p
            while z % p == 0:
                z //= p
        if z == 1:
            return alt
    return z if z in certified else choices.get(z, alt)


visited = 0
answers = []


def go(a, xs, low, u, d):
    global visited
    visited += 1
    M = prod(xs) << a
    if M*d > limit or d > u or d % 2 == 0 or gcd(M, d) != 1:
        return
    if d == u:
        assert (2**a+1)*prod(x+1 for x in xs) == 2*M
        answers.append(M)
        return
    bits = (u & -u).bit_length()-1
    if not bits:
        return
    low = max(low, -(-d//(u-d)))
    q = choose(d)
    if q:
        assert q in certified and d % q == 0

    # Optimistic factors in increasing size. Deliberately omit the small
    # mandatory-power cost test. Compute the full reduced ratio at each step.
    rem = limit // M
    classes, candidates = set(), []
    left, right = u, d
    for i in range(bisect_left(table, (low,)), len(table)):
        c, p = table[i]
        if M % p == 0 or d % (p*c) == 0:
            continue
        if c > rem or len(classes) >= bits:
            return
        # An odd prime divisor of M must be absent from the next denominator.
        if gcd(M >> a, (c+1)//gcd(c+1, u)) > 1:
            continue
        candidates.append((c, p))
        if p in classes:
            continue
        rem //= c
        classes.add(p)
        left *= c
        right *= c+1
        if right >= left:
            break
    else:
        # Beyond the table permit repetitions for the upper estimate.
        t = max(low, 250001)
        for _ in range(bits-len(classes)):
            if rem < t:
                return
            rem //= t
            left *= t
            right *= t+1
            if right >= left:
                break
        else:
            return

    def add(c, bound):
        x, y = u*c, d*(c+1)
        h = gcd(x, y)
        if M*c*(y//h) <= limit:
            go(a, xs+(c,), bound, x//h, y//h)

    # Each split is exhaustive independently of the other implementation.
    if candidates and (not q or (len(candidates)>1 and
            ((q < 90 and low < 21) or (q < 24 and low < 60)))):
        for c, p in candidates[:2]:
            add(c, c+2)
        go(a, xs, c+2, u, d)
    elif q:
        v = 1
        while d % (q*v) == 0:
            v *= q
        while M*d*v <= limit*gcd(v,d):
            if v >= low:
                add(v, low)
            v *= q
    else:
        raise RuntimeError(("Missing split", a, d, low))


if __name__ == "__main__":
    for a in range(1, 167):
        go(a, (), 3, 2**(a+1), 2**a+1)
        if a % 10 == 0:
            print(a, visited, answers, flush=True)
    assert sorted(answers) == [6, 60, 90, 87360, 146361946186458562560000]
    print("Checked", visited, "states.", sorted(answers))
