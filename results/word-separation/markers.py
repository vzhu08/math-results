"""Finite checks of the two-row certificates in MARKERS.md (standard Python)."""
from itertools import product
from random import Random


def prefix(x, y):
    for i, (c, d) in enumerate(zip(x, y)):
        if c != d:
            return i
    return min(len(x), len(y))


def nested(s, partner, past, future):
    # The first mismatch exists in s precisely when the matched part is shorter.
    # At equality the two comparisons inspect the very same letter in s.
    return (prefix(s, partner) + prefix(s[::-1], future[::-1]) < len(s)
            or prefix(s, past) + prefix(s[::-1], partner[::-1]) < len(s))


def certificate(pairs):
    for i, (a, b) in enumerate(pairs):
        c, d = pairs[(i + 1) % len(pairs)]
        u, v = pairs[i - 1]
        if len(a) - len(b) != len(c) - len(d):
            return 1
        if abs(len(a) - len(d)) != abs(len(b) - len(c)):
            return 2
        if nested(a, b, u, c) or nested(b, a, v, d):
            return 3
    return 0


def check(pairs, counts):
    target = len(set(pairs)) > 1 and any(x != y for x, y in pairs)
    found = certificate(pairs)
    assert bool(found) == target, pairs
    counts[found] += 1


if __name__ == "__main__":
    words = ["", "a", "b", "aa", "ab", "ba", "bb"]
    totals = [0] * 4
    for row in product(product(words, repeat=2), repeat=3):
        check(row, totals)
    print("All six blocks of length at most two", totals)
    rng = Random(3049)
    totals = [0] * 4
    for sample in range(24000):
        q = rng.choice([3, 5, 7, 11])
        x, y = rng.randrange(13), rng.randrange(13)
        pairs = []
        for _ in range(q):
            a, b = ((x, y) if sample % 2 else (rng.randrange(13),) * 2)
            pairs.append(tuple("".join(rng.choices("abc", k=n)) for n in (a, b)))
        check(pairs, totals)
    print("Random periodic length patterns", totals)
