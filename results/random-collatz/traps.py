"""Finite checks for TRAPS.md. Run with Python 3.8+ without -O."""

from fractions import Fraction as F
from functools import lru_cache


def normalize(q):
    return q if (q.numerator - q.denominator) % 4 == 0 else -q


def child(q, letter):
    v = 3 * q + (1 if letter == "V" else -1)
    if not v:
        return None
    return normalize(v / (v.numerator & -v.numerator))


def table():
    values = list(map(F, "1 1/5 -1/3 5/9 1/9 -1/27 7/27 11/27 29/81 5/81".split()))
    # Zero-based indices in the displayed table.
    expected = [(0, 0), (1, 1), (0, None), (2, 2), (2, 2),
                (3, 4), (4, 4), (4, 3), (5, 6), (7, 5)]
    for v, row in zip(values, expected):
        assert normalize(v) == v
        for branch, i in zip("UV", row):
            assert child(v, branch) == (values[i] if i is not None else None)
    seen = {F(1, 5)}
    for start, end, word in [(1, F(23, 243), "VVUU"), (F(1, 9), F(13, 81), "VUU"),
                             (F(11, 27), F(71, 243), "VUUU")]:
        v = F(start)
        while v in values:
            seen.add(v)
            v = (1 - 2 * v) / 3
        assert v == end
        for letter in word:
            v = child(v, letter)
        assert v == F(-5, 3)
    assert seen == set(values)


def v2(x):
    assert x
    return (x & -x).bit_length() - 1


def height(x):
    return max(v2(y - s) for y in (x, 5*x) for s in (-1, 1))


def transition_check():
    count = 0
    for x in range(3, 200001, 2):
        h = height(x)
        if h < 6:
            continue
        powers = set()
        for sign in (-1, 1):
            y = 3*x + sign
            k = v2(y)
            powers.add(k)
            assert height(y >> k) == h - k
            count += 1
        assert powers == ({1, 2} if x % 8 in (1, 7) else {1, 3})
    return count


def cylinder_check():
    # Necessary intervals of real starts, in units of 3^(-n) at depth n.
    modulus = 4096
    intervals = {x: (-2, 2) for x in range(1, modulus, 2)}
    scale = 1
    sizes = []
    for n in range(1, 16):
        new = {}
        for x in intervals:
            lo, hi = -6*scale, 6*scale
            for sign in (-1, 1):
                w = (3*x + sign) % modulus
                if not w:
                    if not any(modulus*max(a, -b) <= 7*scale
                               for a, b in intervals.values()):
                        break
                    continue
                power = w & -w
                children = [intervals[y] for y in range(w//power, modulus, modulus//power)
                            if y in intervals]
                if not children:
                    break
                lo = max(lo, power * min(a for a, b in children) - sign*scale)
                hi = min(hi, power * max(b for a, b in children) - sign*scale)
            else:
                if lo <= hi:
                    new[x] = (lo, hi)
        intervals = new
        scale *= 3
        sizes.append(len(intervals))
    assert all(x % 64 in (1, 63) or (5*x) % 64 in (1, 63) for x in intervals)
    assert len(intervals) == 4
    return sizes


@lru_cache(None)
def exact(x, n):
    """All allowed real starts times 3**n, possibly an empty interval."""
    if n == 0:
        return -2, 2
    scale = 3**(n-1)
    lo, hi = -6*scale, 6*scale
    for sign in (-1, 1):
        w = 3*x + sign
        power = w & -w
        a, b = exact(w//power, n-1)
        lo = max(lo, power*a - sign*scale)
        hi = min(hi, power*b - sign*scale)
    return lo, hi


def sharpness():
    q = F(1)
    for _ in range(3):
        q = ((1 << 40)*q - 1) / 27
    q = ((1 << 40)*q + 5) / 81
    modulus = 1 << 164
    x = q.numerator * pow(q.denominator, -1, modulus) % modulus
    assert x == 16432898159795316839954494602590462827900841126773
    assert height(x) <= 5
    a, b = exact(x, 14)
    assert (a, b) == (262477, 311629)
    assert a <= F(5, 81)*3**14 <= b
    a, b = exact(x, 15)
    assert a > b


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    table()
    print("Deep transitions checked", transition_check())
    print("Surviving odd residue classes", cylinder_check())
    sharpness()
    print("Sharp horizon 15 for escape beyond 2 at a visit.")
