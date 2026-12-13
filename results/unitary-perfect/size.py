"""Exhaustively list unitary perfect n <= 10^100. Python 3.9+, standard library."""
from bisect import bisect_left
from functools import lru_cache
from math import gcd
from pathlib import Path

LIMIT = 10**100
ROOT = Path(__file__).resolve().parent
EXPECTED = [6, 60, 90, 87360, 146361946186458562560000]
SMALL = 250000
if not __debug__:
    raise SystemExit("Run without -O")

# Trial division by all smaller possible prime factors, via a sieve.
composite = bytearray(SMALL + 1)
primes = []
powers = []
for p in range(2, SMALL + 1):
    if composite[p]:
        continue
    primes.append(p)
    for j in range(p*p, SMALL + 1, p):
        composite[j] = 1
    if p != 2:
        x = p
        while x <= SMALL:
            powers.append((x, p))
            x *= p
powers.sort()
short = powers[:bisect_left(powers, (1600,))]
known = set(primes)


def certificates():
    # The order of g mod p is p-1, so p is prime.
    with (ROOT / "primes.txt").open() as f:
        for line in f:
            p, g, *divisors = map(int, line.split())
            assert p > SMALL and 1 < g < p and pow(g, p-1, p) == 1
            cofactor = p - 1
            for q in divisors:
                assert q in known and cofactor % q == 0
                assert pow(g, (p-1)//q, p) != 1
                while cofactor % q == 0:
                    cofactor //= q
            assert cofactor == 1
            known.add(p)
    with (ROOT / "factors.txt").open() as f:
        for line in f:
            b, p = map(int, line.split())
            assert p in known and b > 1 and b % p == 0
            hint[b] = p


hint = {}
trial = [p for p in primes if 2 < p < 1700]


@lru_cache(maxsize=300000)
def demand(b):
    """Only return a certified prime divisor. No choice is needed for a minimum split."""
    y = b
    last = 0
    for p in trial:
        if p*p > y and y <= SMALL:
            assert y in known and b % y == 0
            return y
        if y % p == 0:
            last = p
            while y % p == 0:
                y //= p
            if y == 1:
                return p
    if y in known:
        return y
    return hint.get(y, last)


def first_candidates(t, r, b, H, assigned, size):
    """None proves a shortfall. Otherwise return an initial list of candidate minima."""
    # Compute the largest possible remaining product of ratios, stopping as
    # soon as it can attain 2^r H / b. Include each prime base at most once.
    left, right = H << r, b
    options = []
    seen = set()
    for j in range(bisect_left(short, (t,)), len(short)):
        c, p = short[j]
        if c > size or not r:
            return None
        if assigned % p == 0 or b % (c*p) == 0:
            continue
        if gcd(assigned, (c+1)//gcd(H, c+1)) != 1:
            continue
        options.append((c, p))
        if p in seen:
            continue
        seen.add(p)
        left *= c
        right *= c+1
        if left <= right:
            return options
        size //= c
        r -= 1
    # Beyond the table, allow every integer and ignore all restrictions
    # except order, size and the remaining number of slots.
    c = max(t, 1600)
    while r and c <= size:
        left *= c
        right *= c+1
        if left <= right:
            return options
        size //= c
        r -= 1
        c += 1
    return None


def fits(t, b, H, assigned, slack):
    """Extra powers required at small primes cannot cost more than slack."""
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if b % p:
            continue
        v = p
        while b % (v*p) == 0:
            v *= p
        while v < t or gcd(assigned, (v+1)//gcd(H, v+1)) != 1:
            v *= p
            slack //= p
            if slack == 0:
                return False
    return True


def search(a):
    found = []
    nodes = 0

    def walk(M, r, H, b, lower):
        nonlocal nodes
        nodes += 1
        if M*b > LIMIT or r < 0:
            return
        u = H << r
        if u == b:
            found.append(M)
            return
        if u < b or r == 0:
            return
        assert b > 1
        t = max(lower, (u-1)//(u-b))
        room = LIMIT//M
        # M includes the power of two, so use its odd part here.
        assigned = M >> a
        if t > room or not fits(t, b, H, assigned, room//b):
            return
        opts = first_candidates(t, r, b, H, assigned, room)
        if opts is None:
            return

        def extend(c, p, floor):
            # A full new odd component c=p^e, with p unassigned.
            assert assigned % p and b % (p*c)
            v = ((c+1) & -(c+1)).bit_length()-1
            if v > r:
                return
            # Reduce u*c/(b*(c+1)) directly.
            num, den = H*c, b*((c+1) >> v)
            g = gcd(num, den)
            den //= g
            if M*c*den <= LIMIT and gcd(assigned*p, den) == 1:
                walk(M*c, r-v, num//g, den, floor)

        q = demand(b)
        # Select the less costly split. Its correctness does not depend on
        # which of the two rules is used.
        small = (t < 21 and q < 90) or (t < 60 and q < 24)
        if opts and (not q or (small and len(opts) >= 2)):
            head = opts[:2]
            for c, p in head:
                extend(c, p, c+2)
            walk(M, r, H, b, head[-1][0]+2)
        elif q:
            assert q in known and b % q == 0
            base = q
            while b % (base*q) == 0:
                base *= q
            c = base
            while c < t:
                c *= q
            while c <= room//(b//base):
                extend(c, q, t)
                c *= q
        else:
            # No factor hint. Enumerate all possible minima directly.
            top = r*u//(u-b)
            assert top <= SMALL, (a, b, top)
            for j in range(bisect_left(powers, (t,)), bisect_left(powers, (top+1,))):
                c, p = powers[j]
                if assigned % p and b % (c*p):
                    extend(c, p, c+2)

    walk(2**a, a+1, 1, 2**a + 1, 3)
    return nodes, found


def main():
    certificates()
    total, answers = 0, []
    a = 1
    while (1 << a) * ((1 << a) + 1) <= LIMIT:
        count, new = search(a)
        total += count
        answers.extend(new)
        if new or a % 10 == 0:
            print("a", a, "nodes so far", total, "solutions here", new, flush=True)
        a += 1
    assert sorted(answers) == EXPECTED
    print("Verified through", LIMIT, "nodes", total, "answers", sorted(answers))


if __name__ == "__main__":
    main()
