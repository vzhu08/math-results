"""Check the 19-smooth input table and the complementary-pair exclusion."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
from random import Random
import re
import subprocess
import sys


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)
MASK = (1 << 64)-1


def read_table(path):
    vals = []
    for line in path.read_text(encoding="utf8").splitlines():
        if line and not line.startswith("#"):
            hit = re.match(r"\d+: (\d+) \+ (\d+) = (\d+) ", line)
            a, b, c = map(int, hit.groups())
            assert 0 < a <= b and a+b == c and gcd(a, b) == 1
            vals.append((a, b))
    assert len(set(vals)) == len(vals) == 3649
    assert min(vals) == (1, 1)
    return sorted(vals)[1:]


def write_keys(pairs, prefix):
    gen = Random(480357)
    weights = [gen.getrandbits(64) for _ in PRIMES]

    def valuation_hash(n):
        s = 0
        for p, w in zip(PRIMES, weights):
            while n % p == 0:
                n //= p
                s += w
        assert n == 1
        return s

    D = lcm(*(a+b for a, b in pairs))
    rows = []
    for a, b in pairs:
        c = valuation_hash(a+b)
        u, v = valuation_hash(a)-c, valuation_hash(b)-c
        h = D//(a+b)*(b-a)*712917499 + v-u
        rows.append(f"{a} {b} {h & MASK} {u & MASK} {v & MASK}\n")
    Path(prefix + ".dat").write_text("".join(rows))


def verify(pairs, prefix):
    labels = {}
    for i, (a, b) in enumerate(pairs, 1):
        labels[-i], labels[i] = Fraction(a, a+b), Fraction(b, a+b)
    groups = {}
    lines = Path(prefix + ".lines").read_text().splitlines()
    for row in lines:
        _, *idx = map(int, row.split())
        support = frozenset(map(abs, idx))
        assert len(idx) == len(support) == 6
        x = [labels[i] for i in idx]
        if sum(x) == 3 and (r := prod(x)) == prod(1-y for y in x):
            groups.setdefault(r, set()).add(support)
    print("Hits", len(lines), "exact supports", sum(map(len, groups.values())))
    hist = Counter(map(len, groups.values()))
    print("Support multiplicities", sorted(hist.items()))
    assert hist == {1: 92779, 2: 810, 3: 19, 4: 1}
    disjoint = 0
    norms = {i: y*(1-y) for i, y in labels.items() if i > 0}
    for r, supports in groups.items():
        if len(supports) == 4:
            print("Four", r)
        for a, b, c in combinations(supports, 3):
            if len(a | b | c) < 18:
                continue
            disjoint += 1
            rows = [(i, j, k) for i in a for j in b for k in c
                    if norms[i]*norms[j]*norms[k] == r]
            print("Disjoint", r, "possible rows", len(rows))
            assert not rows
    assert disjoint == 6
    print("Disjoint triples", disjoint)
    print("No admissible family of columns")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    xs = read_table(Path(sys.argv[1]))
    stem = sys.argv[2]
    write_keys(xs, stem)
    subprocess.run([sys.argv[3], stem], check=True)
    verify(xs, stem)
