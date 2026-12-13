"""Exclude the R1 interval. Python 3.9+, standard library only, exact integers."""
from functools import lru_cache
from math import gcd, isqrt
from itertools import combinations


@lru_cache(maxsize=200000)
def keep(x):
    """One-sided tests. Extra composites are harmless."""
    if x > 71 and gcd(x, 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71) > 1:
        return False
    return x >= 3 and all(a == x or pow(a, x-1, x) == 1 for a in (2, 3, 5))


def choose(s, cap):
    """Yield (product, subtuple) once per submultiset with product <= cap."""
    yield 1, ()
    for i, r in enumerate(s):
        if r > cap:
            break  # s is nondecreasing
        if i and s[i-1] == r:
            continue
        for d, t in choose(s[i+1:], cap // r):
            yield r*d, (r,) + t


def prefixes(q):
    # Target A/B is the ratio still needed for the unplaced components.
    leaves = []
    def visit(s, A, B, lo):
        if tuple(sorted(s)) != s or B >= A:
            raise ArithmeticError("prefix invariant")
        y = 1 << lo.bit_length()
        left = A * (y-2)**2 * (q-1)**3 * q**2
        right = B * y**2 * q**3 * (q**2+1)
        for r in s:
            x = 2*r * (1 + lo // (2*r))
            left *= x-2
            right *= x
        if left > right:
            return
        if lo >= q:
            leaves.append(s)
            return
        hi = min(q, lo*2)
        for d, t in choose(s, hi // 2):
            b = 2*d
            while b <= lo:
                b *= 2
            while b <= hi:
                p = b-1
                if p not in (5, 7, 13) and (A-B)*p > B and keep(p):
                    remaining = list(s)
                    for r in t:
                        remaining.remove(r)
                    remaining.append(p)
                    g = gcd(A*p, B*b)
                    visit(tuple(sorted(remaining)), A*p//g, B*b//g, p+2)
                b *= 2
        visit(s, A, B, hi)
    visit((5, 5), 25, 16, 3)
    return leaves


def forest(leaves, q, stop):
    cap = stop**2 // 2
    seed = tuple(2**j-1 for j in range(q.bit_length(), cap.bit_length()+1)
                 if keep(2**j-1))
    orders = {t for s in leaves
              for _, t in choose(tuple(sorted(s + seed)), cap) if t}
    values = {}
    for s in sorted(orders, key=len):
        terms = set()
        if len(s) == 1:
            terms.add(s[0])
        for j in range(1, len(s)):
            # Last position always belongs to the second group.
            for sub in combinations(range(len(s)-1), j):
                a = tuple(s[i] for i in sub)
                b = tuple(s[i] for i in range(len(s)) if i not in sub)
                for x in values[a]:
                    for y in values[b]:
                        if x*y > cap:
                            break
                        terms.add(x*y)
        queue = list(terms)
        while queue:
            x = queue.pop()
            if x >= (q*q+1)//2 and isqrt(2*x-1)**2 == 2*x-1:
                raise ArithmeticError(("possible square", x, s))
            b = 2*x
            while b <= q:
                b *= 2
            while b <= cap+1:
                if b-1 not in terms and keep(b-1):
                    terms.add(b-1)
                    queue.append(b-1)
                b *= 2
        values[s] = sorted(terms)
    return len(values), sum(map(len, values.values()))


if __name__ == "__main__":
    print("lower power, prefix leaves, submultisets, values")
    for k in range(8, 15):
        q = 10**k + 1
        leaves = prefixes(q)
        print(k, len(leaves), *forest(leaves, q, 10**(k+1)), flush=True)
    if prefixes(10**15 + 1):
        raise ArithmeticError("unresolved tail")
    print("No survivors above 10^8.")
