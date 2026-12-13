"""Finite checks for the binary-register construction. Python 3.7+, no packages."""

from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import product


def test_coverage():
    slopes = ((3, 6, 4), (15, 30, 20))
    pairs = 0
    for p in (59, 67, 83, 107):
        for choices in slopes:
            points = {(x, a * x * x % p) for a in choices for x in range(p)}
            counts = Counter(
                ((x + u) % p, (y + v) % p)
                for x, y in points for u, v in points
            )
            assert len(counts) == p * p and max(counts.values()) <= 18
            pairs += len(points) ** 2
    return pairs


def digit_color(x):
    # This finite check uses the base-five digits at even positions.
    # Equal colors force nonzero differences to have odd 5-adic order.
    # This easy test color does not give the asymptotic size estimate.
    ans, weight = 0, 1
    while x:
        ans += weight * (x % 5)
        weight *= 5
        x //= 25
    return ans


def test_labels(p):
    assert p % 8 == 3 and all(p % d for d in range(2, p) if d * d <= p)
    colors = [digit_color(x) for x in range(p)]
    collisions = 0
    # All unequal pairs surviving parity and bin tests have signed
    # differences A,B with A>0 after swapping, b*A = -a*B exactly.
    for a, b in product((3, 6, 4), (15, 30, 20)):
        for A in range(2, p // 100 + 1, 2):
            if b * A % (2 * a):
                continue
            B = -(b * A // a)
            if 100 * abs(B) >= p:
                continue
            for mid in range(-B // 2, p + B // 2):
                u, up = mid + A // 2, mid - A // 2
                v, vp = mid + B // 2, mid - B // 2
                if 100 * u // p != 100 * up // p or 100 * v // p != 100 * vp // p:
                    continue
                assert u + up == v + vp and 0 <= up < u < p
                assert colors[u] != colors[up] or colors[v] != colors[vp]
                collisions += 1
    assert collisions > 0
    return collisions


def test_carries():
    # A run consists of 1 to 3 bits. The two free pieces are packed.
    # Try every pair of raw words, then reconstruct the required correction.
    count = 0
    for widths in product(range(1, 4), repeat=4):
        n = sum(widths)
        bases = [1 << h for h in widths]
        offsets = [sum(widths[:i]) for i in range(4)]
        for sums in product(*(range(2 * b - 1) for b in bases)):
            actual = sum(z << i for z, i in zip(sums, offsets))
            packed = (sums[1] + bases[1] * sums[3]) % (bases[1] * bases[3])
            target = (sums[0] % bases[0] + ((packed % bases[1]) << offsets[1])
                      + ((sums[2] % bases[2]) << offsets[2])
                      + ((packed // bases[1]) << offsets[3]))
            carry = 0
            for j in range(4):
                expected = sums[1] // bases[1] if j == 3 else 0
                correction = expected - carry
                assert -1 <= correction <= 1
                actual += correction << offsets[j]
                carry = (sums[j] + expected) // bases[j]
            assert actual - (carry << n) == target
            count += 1
    return count


def schedules():
    # Use normalized time and four positions per step. Repeating a
    # partition at extra stage exponents preserves the nesting checks.
    L, old_width = 256, 32
    ordinary = {(u, u + old_width) for u in range(0, L - 2*old_width, old_width)}
    for d in (8, 16, 16, 16, 32, 32, 64, 64):
        w = L // d
        assert w in (old_width, 2 * old_width)
        merge = w == 2 * old_width
        cut = L - 2 * old_width
        hole = None
        for step in range(d):
            for quarter in range(4):
                s = L + step*w + quarter*(w//4)
                if merge and step < d - 1:
                    start = step*w
                    if quarter == 1:
                        hole = start, start + w
                        ordinary.remove((start, start + old_width))
                        ordinary.remove((start + old_width, start + w))
                    if quarter == 2:
                        ordinary.add(hole)
                        hole = None
                if quarter == 3 and (step or not merge):
                    ordinary.add((cut, cut + w))
                    cut += w
                free = [(cut, s)] + ([hole] if hole else [])
                partition = sorted(list(ordinary) + free)
                assert partition[0][0] == 0 and partition[-1][1] == s
                assert all(a[1] == b[0] for a, b in zip(partition, partition[1:]))
                assert w <= 2 * (s - cut) <= 8 * w
                yield s, ordinary.copy(), free
        assert cut == 2*L - 2*w
        assert ordinary == {(u, u+w) for u in range(0, cut, w)}
        L *= 2
        old_width = w


def test_schedule():
    previous = []
    ever = set()
    for s, ordinary, free in schedules():
        if previous:
            before = previous[-1][1]
            assert before <= ordinary or ordinary <= before
        partition = sorted(list(ordinary) + free)
        cuts = [u for u, _ in partition] + [s]
        starts = sorted(lo for lo, hi in ordinary)
        ends = sorted(hi for lo, hi in ordinary)
        assert all(cuts[bisect_right(cuts, lo)] >= hi for lo, hi in ever)
        for t, _, old_free in previous:
            assert t < s
            overlap = sum(bisect_left(starts, b) - bisect_right(ends, a)
                          for a, b in old_free)
            assert overlap + 1 <= 30
        ever.update(ordinary)
        previous.append((s, ordinary, free))
    return len(previous)


def test_groups():
    # Split old lists where future registers touching the old free word
    # or the high bits can separate them. Work with 4 extra high bits.
    states = list(schedules())
    cases = 0
    largest = 0
    for i, (t, old, free) in enumerate(states[:-2]):
        active = free + [(t, states[i+1][0] + 4)]
        cuts = set()
        for k in (i-1, i+1):
            if k >= 0:
                for interval in old - states[k][1]:
                    cuts.update(interval)
        for s, ordinary, moving in states[i+2:]:
            # Only intervals meeting active bits need a boundary.
            for lo, hi in active:
                for a, b in ordinary:
                    if a < hi and b > lo:
                        cuts.update((a, b))
                if any(a < hi and b > lo for a, b in moving):
                    for a, b in moving:
                        cuts.update((a, b))
            cases += 1
        inside = sorted(c for c in cuts if 0 < c < t)
        assert all(inside[bisect_right(inside, a):bisect_left(inside, b)] == []
                   for a, b in old)
        largest = max(largest, len(inside))
    return cases, largest


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert digit_color(25) == 5 and digit_color(6) == digit_color(1) == 1
    print("Ordered plane pairs", test_coverage())
    print("Bin collisions separated", sum(test_labels(p) for p in (3011, 6619, 12011)))
    print("Boundary corrections", test_carries())
    print("Schedule states", test_schedule())
    print("Later stage pairs and maximum interior cuts", *test_groups())
