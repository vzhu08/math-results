"""Construct branch hints for the Lean checker. No output here is trusted."""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from math import gcd

BOUND = 10**100
CAP = 1600


def small_primes(n):
    composite = bytearray(n+1)
    for p in range(2, n+1):
        if not composite[p]:
            yield p
            for i in range(p*p, n+1, p):
                composite[i] = 1


def powers(p):
    v = p
    while v <= CAP:
        yield v
        v *= p


def take(m, u, b, c, low):
    """Return the child exactly when it would be read by the corresponding rule."""
    x, y = u*c, b*(c+1)
    g = gcd(x, y)
    d = y//g
    if m*c*d <= BOUND and gcd(m*c, d) == 1:
        return m*c, x//g, d, low


def forced(m, u, b, low, q):
    k, c = 0, q
    children = []
    while m*c*(b//gcd(b, c)) <= BOUND:
        if c >= low:
            child = take(m, u, b, c, low)
            if child:
                children.append(child)
        c *= q
        k += 1
    return ('d', q, k, children)


def tail(z, r, x, y, t):
    """Best allowed length if every remaining component is at least t."""
    # The binary search and the final tests are over integers, including equality.
    if z*t**r > BOUND:
        lo, hi = 0, r
        while hi-lo > 1:
            mid = (hi+lo)//2
            if z*t**mid <= BOUND:
                lo = mid
            else:
                hi = mid
        r = lo
    if x*t**r > y*(t+1)**r:
        return r


class Search:
    def __init__(self, data):
        self.primes = set(small_primes(250000))
        self.trial = sorted(p for p in self.primes if 2 < p < 1700)
        self.table = sorted((x, p) for p in self.trial for x in powers(p))
        self.witness = {}
        for line in (data / 'primes.txt').read_text().splitlines():
            p, g, *qs = map(int, line.split())
            self.witness[p] = g, qs
        self.primes.update(self.witness)
        self.hints = dict(tuple(map(int, s.split())) for s in
                          (data / 'factors.txt').read_text().splitlines())
        self.count = Counter()
        self.answers = []
        self.used = set()
        self.top = 0

    @lru_cache(maxsize=300000)
    def choose(self, b):
        # Follow the published search's demand order, consulting hints only
        # after trial division. Record alternative small divisors too.
        candidates = []
        for p in self.trial:
            if p*p > b and b <= 250000:
                candidates.append(b)
                break
            if b % p == 0:
                candidates.append(p)
                while b % p == 0:
                    b //= p
                if b == 1:
                    break
        else:
            if b in self.primes:
                candidates.append(b)
            elif b in self.hints:
                candidates.append(self.hints[b])
        return tuple(reversed(candidates))

    def estimate(self, m, u, b, t):
        """Return a certified tail proposal, or the endpoints for a minimum split."""
        # Test the exact slot and product caps before every optimistic replacement.
        x, y, z, r = u, b, m, (u & -u).bit_length()-1
        start = bisect_left(self.table, (t,))
        if start == len(self.table):
            j = tail(z, r, x, y, t)
            return (('p', 0, 0, j), []) if j is not None else (None, [])
        first = []
        for i in range(start, len(self.table)):
            c, _ = self.table[i]
            j = tail(z, r, x, y, c)
            if j is not None:
                return ('p', t, i-start, j), first
            if gcd(c, m) != 1:
                continue
            den = b*(c+1)
            if gcd(m*c, den//gcd(den, u*c)) != 1:
                continue
            if len(first) < 2:
                first.append(i)
            if gcd(z, c) != 1:
                continue
            x, y, z, r = x*c, y*(c+1), z*c, r-1
            if x <= y:
                return None, first
        return None, first

    def split(self, state):
        m, u, b, l = state
        self.count['nodes'] += 1
        if u == b:
            self.answers.append(m)
        if u <= b or u % 2:
            return ('e',)
        t = max(l, (u-1)//(u-b))
        qs = self.choose(b)
        q = qs[0] if qs else None
        proposal = forced(m, u, b, t, q) if q else None
        if proposal and not proposal[3]:
            return self.use(proposal)

        prune, first = self.estimate(m, u, b, t)
        if prune and prune[2] <= 4:
            return self.use(prune)
        # A single forced contradiction is often cheaper than a long ratio estimate.
        for p in qs[1:]:
            if p >= 17 or prune is None:
                alt = forced(m, u, b, t, p)
                if not alt[3]:
                    return self.use(alt)
        if prune:
            return self.use(prune)
        if first and (not q or (len(first) > 1 and
                      ((t < 21 and q < 90) or (t < 60 and q < 24)))):
            start = bisect_left(self.table, (t,))
            children = []
            for i in first:
                c, _ = self.table[i]
                child = take(m, u, b, c, c+1)
                if child:
                    children.append(child)
            self.top = max(self.top, c)
            return self.use(('m', t, first[-1]-start+1, children, (m, u, b, c+1)))
        if not q:
            raise ValueError(('uncovered node', state))
        return self.use(proposal)

    def use(self, part):
        self.count[part[0]] += 1
        self.count[part[0]+'Steps'] += part[2]
        if part[0] == 'd':
            self.used.add(part[1])
        if part[0] == 'p' and part[1]:
            i = bisect_left(self.table, (part[1],)) + part[2]
            self.top = max(self.top, self.table[i][0])
        return part
