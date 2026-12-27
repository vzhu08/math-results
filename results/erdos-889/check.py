"""The largest lower-case v_1 exception of Erdős and Selfridge.

Run python -B check.py. Python 3.7 or newer, standard library only.
The prior 210 divisibility and height bound are mathematical inputs.
This file checks the finite assertions in the accompanying proof.
"""
from bisect import bisect_right
from functools import lru_cache
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O to enable the proof checks")


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    r = 2
    while r*r <= n:
        if sieve[r]:
            sieve[r*r::r] = bytes(n//r - r + 1)
        r += 1
    return [r for r in range(2, n+1) if sieve[r]]


BOUND = 1500000
HEIGHT = 2097152
P = primes(BOUND)
SMALL = primes(5041)


def endpoints():
    # Two distinct primes > k would give (k+1)^2 <= 330+k.
    assert all(sum((330+k) % q == 0 for q in SMALL if q > k) <= 1
               for k in range(1, 18))
    assert 19**2 > 330+18
    n = 1
    for q in P:
        n *= q
        if n.bit_length() > HEIGHT:
            return q
    raise AssertionError("Primorial too small")


def character(q, ell, root):
    """Multiplicative character with additive values modulo ell."""
    assert (q-1) % ell == 0
    power = (q-1)//ell
    for a in range(2, q):
        h = pow(a, power, q)
        if h != 1:
            break
    labels = {pow(h, j, q): j for j in range(ell)}
    assert len(labels) == ell and pow(h, ell, q) == 1
    if root:
        assert ell == 2 and q % 8 == 1

    def at(r):
        # In the modified 2-column use a square root of 2 modulo q.
        exponent = power//2 if root and r == 2 else power
        return labels[pow(r, exponent, q)]
    return at


def arithmetic(ell, length):
    """Pack independent coordinates without inter-coordinate carries."""
    if ell == 2:
        return 1, int.__xor__
    bits = ell.bit_length()
    width = bits+1
    ones = ((1 << (width*length))-1)//((1 << width)-1)
    carry = ones << bits
    adjust = carry - ones*ell

    def add(x, y):
        t = x + y
        # In each field the top bit of t+adjust records t >= ell.
        return t - (((t + adjust) & carry) >> bits)*ell

    for x in range(ell):
        for y in range(ell):
            assert add(x*ones, y*ones) == ((x+y) % ell)*ones
    return width, add


def block(low, high, ell, rows):
    # Consider k avoiding all row primes. The columns are then units.
    width, add = arithmetic(ell, len(rows))
    base = [r for r in P if r <= high and r not in rows]
    maps = [character(q, ell, ell == 2) for q in rows]
    columns, largest = [], {}
    for r in base:
        u = sum(f(r) << (i*width) for i, f in enumerate(maps))
        if r >= low:
            largest[u] = r
        multiples = [u]
        for _ in range(2, ell):
            multiples.append(add(multiples[-1], u))
        columns.append(multiples)
    assert 0 not in largest
    checked = 0

    def visit(d, first, current):
        nonlocal checked
        end = bisect_right(base, high//d)
        for i in range(first, end):
            new_d = d * base[i]
            for x in columns[i]:
                new = add(current, x)
                checked += 1
                # A nontrivial relation either vanishes on this support
                # or, after scaling, represents the column of p > k >= d.
                assert new and largest.get(new, 0) <= new_d
                if i+1 < end and new_d*base[i+1] <= high:
                    visit(new_d, i+1, new)
    visit(1, 0, 0)
    return checked


def band(low, high, terms):
    D = 1
    for ell, m, count in terms:
        assert ell in SMALL and gcd(D, m) == 1
        t = m
        while t % ell == 0:
            t //= ell
        assert t == 1 and m > 1
        D *= m
        values = [q for q in P if q < low and q*q > high and q % m == 1]
        assert len(values) >= 2*count
        totals = [block(low, high, ell, values[i:2*count:2]) for i in (0, 1)]
        print("band", low, high, "power", m, "sums", *totals, flush=True)
    return D


def large():
    # The p-coordinate itself is never doubled.
    A = band(300000, BOUND, [(2, 512, 50), (3, 243, 32)])
    B = band(50000, 300000, [(2, 128, 38), (3, 81, 28), (5, 25, 20)])
    C = band(9000, 50000, [(2, 32, 32), (3, 27, 24), (5, 25, 18), (7, 7, 16)])
    D = band(2300, 9000, [(2, 8, 30), (3, 9, 21), (5, 5, 16),
                         (7, 7, 14), (11, 11, 14)])
    E = band(4000, 9000, [(2, 16, 30)])
    assert (A, B, C, D, E) == (124416, 259200, 151200, 27720, 16)
    for low, power in [(300000, A), (50000, B), (20000, C)]:
        assert (low.bit_length()-1)*power > HEIGHT
    # Use the two orders 2u and 2u/3 for each common exponent u.
    for high, u in [(20000, C//2), (9000, D//8 * (E//2)), (4000, D//2)]:
        assert u % 3 == 0 and u >= 3*high


# Small primes. For a fixed row and column the character is reused.
@lru_cache(None)
def entry(q, ell, root, r):
    return character(q, ell, root)(r)


def full_rank(S, ell, m):
    assert ell in SMALL and m in (ell, ell**2, ell**3, ell**4, ell**5)
    pivots = {}
    for q in SMALL:
        if q >= S[0]:
            break
        if q % m != 1 or q in S:
            continue
        v = [entry(q, ell, ell == 2 and m >= 8, r) for r in S]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                a = pow(v[i], ell-2, ell)
                pivots[i] = tuple(x*a % ell for x in v)
                if len(pivots) == len(S):
                    return True
                break
            v = [(x-v[i]*y) % ell for x, y in zip(v, pivots[i])]
    return False


@lru_cache(None)
def threshold(d):
    # Only comparisons with 2k < 4600 are needed.
    return next((q for q in SMALL if q % (2*d) == 1), 5042)


@lru_cache(None)
def orders(D):
    return sorted(threshold(d) for d in range(2, D+1)
                  if D % d == 0 and (D//d) % 2 and d != 3)


def obstructs(D, k):
    assert 1 <= k < 2300
    if D < k.bit_length():
        return False
    if D >= 3*k and D % 3 == 0 and D > 9:
        return True
    if D > 100000:  # skip this optional test
        return False
    return len(orders(D)) >= 2 and orders(D)[-2] > 2*k


def rank_excludes(p, k, S):
    D = 1
    for ell, m in [(2, 2), (3, 3), (2, 4), (5, 5), (7, 7), (3, 9),
                   (2, 16), (11, 11), (13, 13), (17, 17), (19, 19),
                   (5, 25), (3, 27), (2, 32), (23, 23), (29, 29), (31, 31)]:
        factor = m//2 if ell == 2 and m >= 8 else m
        if m < p and D % factor and full_rank(S, ell, m):
            D *= factor//gcd(factor, D)
            if obstructs(D, k):
                return True
    return False


def hard_pairs():
    supports = [tuple(q for q in SMALL if q <= k and k % q == 0)
                for k in range(2300)]
    failures = []
    for p in SMALL:
        if not 11 <= p < 2300:
            continue
        done = set()
        for k in range(p-1, 0, -1):
            # A successful rank obstruction persists for smaller k
            # having the same set of prime divisors.
            S = (p,) + supports[k]
            if S in done:
                continue
            if rank_excludes(p, k, S):
                done.add(S)
            else:
                failures.append((p, k, S))
    return failures


def valuation(x, r):
    a = 0
    while x % r == 0:
        a += 1
        x //= r
    return a


def signs(R, z, rows):
    return sum(1 << i for i, q in enumerate(rows)
               if pow(R.get(q, 0)+z, (q-1)//2, q) == q-1)


@lru_cache(None)
def binary_span(bases, rows):
    pivots = {}
    for r in bases:
        assert r not in rows
        v = signs({}, r, rows)
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return pivots


def evaluate(S, e, h, t):
    # Here t is prime and all bases in S are units modulo t.
    v = 1
    for r, a in zip(S, e):
        v = v * pow(r, (h*a) % (t-1), t) % t
    return v


def allowed(t, z, R, m, S, e, k):
    if t in R:
        return (R[t]+z) % t == 0
    h = (t-1)//gcd(t-1, m)
    return pow(k-z, h, t) == evaluate(S, e, h, t)


AUX = primes(250)


def consistent(R, m, S, e, k):
    # Each known prime not dividing n has its own first offset.
    used, hits = set(), []
    for q, x in R.items():
        z = (-x) % q
        if z == 0:
            continue
        if z in used:
            return False
        used.add(z)
        if q > S[0] and z <= 250:
            hits.append((z, q))
    for z, q in sorted(hits):
        bases = (q,) + tuple(t for t in AUX
                             if t <= z and allowed(t, z, R, m, S, e, k))
        rows = tuple(t for t in R if t > 2 and (R[t]+z) % t)
        y = signs(R, z, rows)
        pivots = binary_span(bases, rows)
        while y:
            if y.bit_length() not in pivots:
                return False
            y ^= pivots[y.bit_length()]
    return True


def lifts(S, k, m, M, A, active):
    # New constraints for q below p. Group increments by their values.
    rows = [(q, (q-1)//gcd(q-1, m)) for q in SMALL
            if q < S[0] and k % q and gcd(q-1, m) > gcd(q-1, M)]

    def key(v):
        return tuple(evaluate(S, v, h, q) for q, h in rows)

    choices = {}
    for d in product(range(0, m, M), repeat=len(S)):
        choices.setdefault(key(d), []).append(d)
    for a in active:
        wanted = key(tuple(x-y for x, y in zip(A, a)))
        for d in choices.get(wanted, []):
            yield tuple(x+y for x, y in zip(a, d))


@lru_cache(None)
def power_guard(g, k):
    return any(obstructs(D, k) for D in range(2, g+1) if g % D == 0)


STEPS = (2, 4, 12, 60, 120, 240, 720, 5040)


def sieve(p, k, S, counts):
    A = tuple(valuation(k, q) for q in S)
    active = [(0,)*len(S)]
    M = 1
    for m in STEPS:
        assert m % M == 0
        more = [q for q in SMALL if q > p and m % (q-1) == 0]
        fixed = {q: 0 for q in SMALL if q < p}
        fixed[p] = (-k) % p
        nxt = []
        for e in lifts(S, k, m, M, A, active):
            g = m
            for u, v in zip(A, e):
                g = gcd(g, u-v)
            if power_guard(g, k):
                continue
            R = fixed.copy()
            for q in more:
                R[q] = (evaluate(S, e, 1, q)-k) % q
            if consistent(R, m, S, e, k):
                nxt.append(e)
        active, M = nxt, m
        counts[m] += len(nxt)
        if not nxt:
            break
    return active


def small():
    pairs = hard_pairs()
    assert len(pairs) == 367 and max(p for p, k, S in pairs) == 179
    print("remaining pairs", len(pairs), flush=True)
    counts = dict.fromkeys(STEPS, 0)
    left = [(p, k, e) for p, k, S in pairs for e in sieve(p, k, S, counts)]
    print("survivors by modulus", counts, flush=True)
    print("final classes", left, flush=True)
    assert sorted(left) == [(11, 4, (2, 2518)), (11, 4, (2, 5038))]
    for p, k, (a, b) in left:
        assert (pow(11, a, 13)*pow(2, b, 13)-1) % 13 == 0
        assert b >= 3
    # n+3 must be a product of powers of 3 and 13.
    assert all((pow(3, a, 8)*pow(13, b, 8)) % 8 != 7 or
               (pow(3, a, 5)*pow(13, b, 5)) % 5 != 3
               for a, b in product(range(4), repeat=2))


if __name__ == "__main__":
    print("first primorial past cutoff", endpoints(), flush=True)
    small()
    large()
    print("All finite checks passed.")
