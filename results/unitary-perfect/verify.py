"""Independently check the exponent-18 split. Run with python verify.py."""
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run without -O so the checks are enabled")

BOUND = 100000
WALL = 146361946186458562560000
powers = {}
for p in range(3, BOUND + 1, 2):
    if all(p % i for i in range(3, int(p**0.5) + 2, 2)):
        x = p
        while x <= BOUND:
            powers[x] = p
            x *= p
ordered = sorted(powers)


@lru_cache(None)
def decompose(x):
    out = {}
    j = 3
    while j * j <= x:
        while x % j == 0:
            out[j] = j * out.get(j, 1)
            x //= j
        j += 2
    if x != 1:
        out[x] = x
    return out


def ratio(cs):
    # Reduced product of the factors (1+1/c) still to be supplied.
    u, b = 2**19, 2**18 + 1
    for c in cs:
        u *= c
        b *= c + 1
    g = gcd(u, b)
    return u // g, b // g


def budget(cs):
    return 19 - sum(((c+1) & -(c+1)).bit_length() - 1 for c in cs)


def required(cs):
    u, b = ratio(cs)
    assert b % 2 == 1
    return decompose(b)


def viable(cs):
    r = budget(cs)
    if r < 0:
        return False
    q = required(cs)
    return len(q) <= r and all(powers[c] not in q for c in cs)


counts = Counter()


def check(cs, node):
    assert viable(cs)
    u, b = ratio(cs)
    r, q = budget(cs), required(cs)
    if isinstance(node, str):
        counts[node] += 1
        if node == "remaining":
            assert cs == (3, 5, 7, 13) and (u, b, r) == (4096, 4033, 12)
        elif node == "wall":
            n = 2**18
            for c in cs:
                n *= c
            assert u == b and n == WALL
        else:
            assert node in ("gap", "short") and u > b
            m = max(cs[-1] + 2 if cs else 3, (u - 1) // (u - b))
            if node == "gap":
                assert m * (u - b) > r * u
            else:
                x, y = u * m**(r - len(q)), b * (m+1)**(r - len(q))
                for p, w in q.items():
                    while w < m:
                        w *= p
                    x *= w
                    y *= w+1
                assert x > y
        return
    counts["split"] += 1
    top, children = node
    assert u > b and top == r * u // (u - b) and top <= BOUND
    used = {powers[c] for c in cs}
    allowed = []
    for c in ordered:
        if c > top:
            break
        if cs and c <= cs[-1] or powers[c] in used:
            continue
        if (u-b)*c >= b and viable(cs + (c,)):
            allowed.append(c)
    assert [c for c, child in children] == allowed
    for c, child in children:
        check(cs + (c,), child)


if __name__ == "__main__":
    check((), json.loads(Path(__file__).with_name("split.json").read_text()))
    assert counts["wall"] == counts["remaining"] == 1
    print("Verified the partial split at a=18.", dict(counts))
