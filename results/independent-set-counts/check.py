"""Exact certificate checks and independent small caterpillar counts (Python 3.7+)."""
from fractions import Fraction as Q


def envelope(t, e):
    """One-step estimate with four terms before the geometric majorant."""
    w = Q(1001, 1000)
    z = Q(1, 512)
    h = 13 * t + 9 * e
    bound = w ** 3 * h / (13 * (3 * t + 2 * e) + 9 * (2 * t + e))
    for j, (s, r) in enumerate(((t + e, t), (2 * t + e, t + e)), 1):
        for a in range(1, 5):
            bound += w ** (a + j + 1) * h / (22 * 2 ** a * s + 13 * r)
        bound += w ** (j + 1) * h / (22 * s) * (w / 2) ** 5 / (1 - w / 2)
    return bound + z * w ** 2 / (2 - w)


def brute(word):
    """Build actual edges, then enumerate subsets, including the empty set."""
    n = len(word)
    edges = [3 << i for i in range(n - 1)]
    for i, leaves in enumerate(word):
        for _ in range(leaves):
            edges.append((1 << i) | (1 << n))
            n += 1
    independent = [m for m in range(1 << n) if not any(m & uv == uv for uv in edges)]
    return len(independent), sum(not word or not (m >> (len(word) - 1) & 1)
                                 for m in independent)


def compositions(vertices):
    yield ()
    for a in range(vertices):
        for tail in compositions(vertices - a - 1):
            yield (a,) + tail


def scan(word):
    t, e = 1, 1
    zeros = singles = 0
    for a in word:
        t, e = (t << a) + e, t << a
        if a == 0:
            zeros += 1
        else:
            singles += int(zeros % 3 == 0)
            zeros = 0
        assert 0 < e <= t <= 2 * e
        assert (t | e) % (1 << (singles // 2)) == 0
    return t, e


def lower_certificate(t, e):
    """Exact tangent comparisons for digits zero through four."""
    d = 11 * t + 5 * e
    total = Q(0)
    for a, c in enumerate((5306, 2691, 1241, 540, 227)):
        q = Q(c, 10000)
        r = Q((48 << a) + 22, 43)
        assert q ** 10 * r ** 13 <= 1
        x = Q(((16 * t) << a) + 11 * e, d)
        total += q * (23 - 13 * x / r) / 10
    excess = 1907208083463 * (t - e) + 269485908037 * (2 * e - t)
    assert (total - 1) * d == Q(excess, 101241581000000)
    return total


def check_branching(limit):
    """Check distinct images across stopping depths and the two projections."""
    stack = [(3, 2)]
    states = set()
    totals = set()
    leaves = 0
    while stack:
        t, e = stack.pop()
        assert e < t < 2 * e and (t, e) not in states
        states.add((t, e))
        if 3 * (11 * t + 5 * e) > limit:
            assert t + e <= limit
            totals.update((t, t + e))
            leaves += 1
            continue
        for a in range(5):
            v = t << a
            assert (e << a) < v < (e << (a + 1))
            stack.append((v + e, v))
    assert limit ** 13 <= 129 ** 13 * leaves ** 10
    assert leaves <= len(totals) ** 2
    print(leaves, "terminal states producing", len(totals), "distinct totals through", limit)
    return totals


def spectrum(limit):
    """Enumerate words until the next total would exceed the cutoff."""
    seen = set()
    stack = [(1, 1)]
    while stack:
        t, e = stack.pop()
        seen.add(t)
        v = t
        while v + e <= limit:
            stack.append((v + e, v))
            v *= 2
    return seen


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for pair in [(2, 1), (1, 1)]:
        u = envelope(*pair)
        print("upper", pair, u, float(u))
        assert u < Q(998, 1000)
        v = lower_certificate(*pair)
        print("lower", pair, v, float(v))
        assert v > 1
    assert scan((0, 1)) == scan((2,)) == (5, 4)
    assert scan((1, 1, 1)) == (22, 16)
    count = 0
    for word in compositions(11):
        assert scan(word) == brute(word), word
        count += 1
    print(count, "words through 11 vertices including the empty spine")
    seen = spectrum(100000)
    assert check_branching(100000) <= seen
    for bound in (100, 1000, 10000, 100000):
        print(bound, sum(t <= bound for t in seen), "distinct values including 1")
