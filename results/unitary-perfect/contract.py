"""Second R1 check. Enumerate supplies and then contract subsets, Python 3.9+."""
from itertools import product, combinations
from functools import lru_cache
from math import prod, gcd, isqrt


@lru_cache(maxsize=500000)
def possible(n):
    # Necessary even at pseudoprimes. The filter need only retain true primes.
    if n <= 31:
        return n in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    if gcd(n, 200560490130) > 1:  # 31 primorial
        return False
    return pow(7, n-1, n) == 1


def prefixes(R):
    count = 0
    out = set()
    todo = [((5, 5), 4, 3)]
    while todo:
        supply, bits, low = todo.pop()
        count += 1
        d = prod(supply)
        k = 1 + len(supply)
        if (1 << bits) * (low+1)**(k-1) * (low+5) * R**4 < d * (low-1)**k * (R-1)**4:
            continue
        if low >= R:
            out.add(supply)
            continue
        top = min(3*low, R)
        todo.append((supply, bits, top))
        for mask in product((False, True), repeat=len(supply)):
            rem = tuple(x for x, b in zip(supply, mask) if not b)
            odd = d // prod(rem)
            for j in range(1, (top//odd).bit_length()):
                p = (odd << j) - 1
                if p < low or p >= top or p in (5, 7, 13):
                    continue
                if (1 << (bits+j)) >= p*prod(rem):
                    continue
                if possible(p):
                    todo.append((rem + (p,), bits+j, p+1))
    print("prefix", R, count, len(out), flush=True)
    return out


def contract(prefix, R, N):
    hi = (N*N+1)//2
    starts = [2**i-1 for i in range(2, (hi+1).bit_length()+1)
              if R <= 2**i-1 <= hi and possible(2**i-1)]
    seen = set()

    @lru_cache(maxsize=100000)
    def replacements(d):
        return [x for j in range(1, ((hi+1)//d).bit_length())
                if R <= (x := (d << j)-1) <= hi and possible(x)]

    def expand(t):
        if t in seen:
            return
        m = prod(t)
        if m > hi:
            return
        seen.add(t)
        k = isqrt(2*m-1)
        if k >= R and k*k == 2*m-1:
            raise ValueError((k, t))
        for length in range(1, len(t)+1):
            for take in combinations(t, length):
                rest = list(t)
                for a in take:
                    rest.remove(a)
                a = prod(rest)
                # Results are in ascending order, independent of tuple order.
                for p in replacements(m // a):
                    if a*p > hi:
                        break
                    expand(tuple(sorted(rest+[p])))

    for s in prefix:
        pool = s + tuple(starts)
        for j in range(1, len(pool)+1):
            for take in combinations(pool, j):
                expand(tuple(sorted(take)))
    print("contraction", R, len(seen), flush=True)


if __name__ == "__main__":
    if prefixes(10**15):
        raise ValueError("tail is not closed")
    for i in range(8, 15):
        lo = 10**i
        contract(prefixes(lo), lo, 10*lo)
    print("All cases checked.")
