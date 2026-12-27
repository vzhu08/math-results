"""Liu--Liu Proposition 6.2. Run with no argument for checks, or give m >= 1.

The full search enumerates normalized integral frames. The reduced search
uses the one-dense classification proved for this particular family at m >= 4.
All decisions, including the bounds on the neighboring sums, use integers.
"""
from bisect import bisect_left, bisect_right
from itertools import combinations_with_replacement, product
from math import gcd
import sys


def root(n, k):
    """Largest integer with kth power at most n."""
    assert n >= 0 and k > 0
    low, high = 0, 1 << ((n.bit_length() + k - 1) // k)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**k <= n:
            low = mid
        else:
            high = mid
    return low


def ceildiv(n, d):
    return -(-n // d)


def prod(x):
    a, b, c = x
    return a * b * c


def height(A, B, frames):
    return max(abs(B * prod(f[0][i] for i, f in zip(t, frames))
                   - A * prod(f[1][i] for i, f in zip(t, frames)))
               for t in product(range(2), repeat=3))


def dense(A, B):
    """Use exactly one leading (1,1) column and tune two nearby factors."""
    a = max(1, root(B // (4 * A), 3))
    n, d = 2 * B, A * (2 * a + 1)
    s = root((4 * n - 1) // d, 2) + 1
    z = root((d * s * s - 4 * n) // d, 2)
    b = (s - z) // 2
    c = s - b
    return [((1, 1), (a, a + 1)), ((1, 0), (b, 1)), ((1, 0), (c, 1))]


def incumbent(A, B):
    h = root(B // A, 3)
    choices = [[((1, 0), (r, 1)) for r in abc]
               for abc in combinations_with_replacement([h, h + 1], 3)]
    choices.append(dense(A, B))
    return min((height(A, B, f), f) for f in choices)


def directions(bound):
    """Triples of primitive first columns, up to permuting the sites."""
    def rec(limit, prefix):
        if len(prefix) == 3:
            yield tuple(prefix)
            return
        start = prefix[-1] if prefix else (1, 0)
        for p in range(start[0], root(limit, 3 - len(prefix)) + 1):
            for q in range(p + 1):
                if (p, q) >= start and gcd(p, q) == 1:
                    yield from rec(limit // p, prefix + [(p, q)])
    yield from rec(bound, [])


def frames(u, lo, hi):
    p, q = u
    for r in range(lo, hi + 1):
        if q == 0 or q == p:
            yield u, (r, r * q + 1)
            continue
        for e in (-1, 1):
            s, rem = divmod(q * r + e, p)
            if rem == 0 and s > 0:
                yield u, (r, s)


def profile(frames3):
    return tuple(sorted(v[0] for v in frames3))


def exact(A, B):
    """Return minimum, one witness, all minimizing column profiles, count."""
    H, opt = incumbent(A, B)
    profiles = {profile(opt)}
    assert A < B and H < B
    count = 0
    bound = (8 * H**3 + 2 * A * B * H) // (A * B**2)
    for u in directions(bound):
        U = prod(p for p, q in u)
        low = ceildiv(B * U - H, A)
        high = (B * U + H) // A
        M = [H * (p + q) // A for p, q in u]
        if low > high or low**2 > prod(M):
            continue
        options = [list(frames(u[i], ceildiv(low, M[i]),
                               (M[i - 1] * M[i - 2]) // low)) for i in range(3)]
        third = [f[1][0] for f in options[2]]
        for f, g in product(options[0], options[1]):
            r = f[1][0] * g[1][0]
            left = bisect_left(third, ceildiv(low, r))
            right = bisect_right(third, high // r)
            for j in range(left, right):
                triple = (f, g, options[2][j])
                count += 1
                h = height(A, B, triple)
                if h < H:
                    H, opt = h, triple
                    profiles = set()
                if h == H:
                    profiles.add(profile(triple))
    return H, opt, profiles, count


def first(T, n, d):
    """First z <= T/2 with d*z*(T-z) >= n, or a value above T/2."""
    disc = T * T - ceildiv(4 * n, d)
    if disc < 0:
        return T + 1
    return ceildiv(T - root(disc, 2), 2)


def cost(A, B, a, b, c):
    return max(B - A * a * b * c, A * (a + 1) * b * c - B,
               A * (a + 1) * max(b, c))


def seed(A, B):
    """Balance b,c near each of the two neighboring sums, retaining a fallback."""
    f = dense(A, B)
    best = (height(A, B, f), tuple(v[0] for _, v in f))
    lower = root(54 * B // A, 3)
    upper = lower + 1  # 3*cuberoot(2B/A) is irrational in this family
    u = root(54 * upper**3 * B // A, 3)
    j = root((upper**2 - u) // 9, 2)
    for total, center in ((lower, lower // 3), (upper, upper // 3 + 2 * j)):
        for y in range(max(3, (center - 6) | 1), min(center + 6, total - 2) + 1, 2):
            a = (y - 1) // 2
            b = (total - y) // 2
            c = total - y - b
            best = min(best, (cost(A, B, a, b, c), (a, b, c)))
    return best


def choices(A, B, H):
    """Necessary conditions on the sum and odd factor for cost <= H."""
    L = ceildiv(B, H) - 1
    start = 2 + root((54 * (B - H) - 1) // A, 3)
    stop = 2 * L - 1 + 2 * (B + H) // (A * L * L)
    for total in range(max(start, 3 * L + 1), stop + 1):
        S = total - 1
        # AM-GM deficit for (y-1)*b*c.
        D = A * S**3 - 54 * (B - H)
        radius = root(4 * D // (A * S), 2)
        lo = max(3, L + 1, 1 + ceildiv(S - radius, 3))
        hi = min(total - 2 * L, 1 + (S + radius) // 3)
        # Translate all three factors by L and bound the two smaller increments.
        E = 2 * (B + H) - A * L * L * (total - 2 * L + 1)
        cut = 3 * E // (A * L * (total - 3 * L))
        mid = min(hi, L + cut)
        for y in range(lo | 1, mid + 1, 2):
            yield total, y
        for y in range(max(lo, mid + 1, total - 2 * L - cut) | 1, hi + 1, 2):
            yield total, y


def reduced(A, B):
    """Minimize over the one-dense profile. Globally exact for m >= 4."""
    best = seed(A, B)
    assert 0 < best[0] < B
    count = 0
    for total, y in choices(A, B, best[0]):
        R = total - y
        # Increasing and decreasing parts meet at the later crossing.
        j = max(first(R, 2 * B, A * y),
                1 + first(R - 1, 2 * B, A * (y + 1)))
        k = min(R // 2, j)
        a = (y - 1) // 2
        for b in range(max(1, k - 1), k + 1):
            c = R - b
            best = min(best, (cost(A, B, a, b, c), (a, b, c)))
            count += 1
    assert count
    return best[0], best[1], count


def minimum(m):
    """Return the height and three column pairs in the fixed coordinates."""
    if isinstance(m, bool) or not isinstance(m, int) or m < 1:
        raise ValueError("m must be a positive integer")
    A, B = 8**m, 27**m
    if m < 4:
        H, f, _, _ = exact(A, B)
    else:
        H, (a, b, c), _ = reduced(A, B)
        f = [((1, 1), (a, a + 1)), ((1, 0), (b, 1)), ((1, 0), (c, 1))]
    assert H == height(A, B, f)
    assert all(abs(p * s - q * r) == 1 for (p, q), (r, s) in f)
    return H, tuple(f)


def check():
    expected = (16, 256, 5859, 98304, 1769472, 29360128, 545259520,
                9361686528, 172872433664)
    for m, target in enumerate(expected, 1):
        A, B = 8**m, 27**m
        H, f, profiles, n = exact(A, B)
        assert H == target == height(A, B, f)
        assert profiles == {((1, 0), (1, 0), (1, int(m >= 4)))}
        assert 2 * H**3 >= A * (B - H)**2
        print("full", m, H, n, f, flush=True)
    for m in list(range(10, 19)) + [40, 80, 160, 320]:
        A, B = 8**m, 27**m
        h = height(A, B, dense(A, B))
        assert h < B and 3 * h**3 < 2 * A * (B - h)**2
        print("gap", m, "strict", flush=True)
    for m in list(range(4, 41)) + [80, 160, 320]:
        A, B = 8**m, 27**m
        H, (a, b, c), n = reduced(A, B)
        f = [((1, 1), (a, a + 1)), ((1, 0), (b, 1)), ((1, 0), (c, 1))]
        assert H == height(A, B, f) and 1 <= b <= c and a >= 1
        assert 2 * H**3 >= A * (B - H)**2
        if m <= len(expected):
            assert H == expected[m - 1]
        assert minimum(m) == (H, tuple(f))
        print("reduced", m, "trials", n, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required.")
    if len(sys.argv) == 1:
        check()
    elif len(sys.argv) == 2:
        print(minimum(int(sys.argv[1])))
    else:
        raise SystemExit("usage: python -B check_height.py [positive-m]")
