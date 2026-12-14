"""Exact projection and insertion tests for ROUTING.md, no random samples."""
from collections import Counter
from fractions import Fraction
from itertools import permutations


def matchings(ports):
    if not ports:
        yield ()
        return
    for i, y in enumerate(ports[1:], 1):
        for rest in matchings(ports[1:i] + ports[i+1:]):
            yield ((ports[0], y),) + rest


def check_bridges(b):
    # S acts on 0..b-1, H preserves the pairs (0,1),(2,3),...
    fixed = tuple(range(b, 2*b))
    group = [t+fixed for t in permutations(range(b))
             if all(t[j] ^ 1 == t[j+1] for j in range(0,b,2))]
    counts, sums, restricted = Counter(), Counter(), Counter()
    values = {}
    for edges in matchings(tuple(range(2*b))):
        mate = dict(edges)
        mate.update((y,x) for x,y in edges)
        seen = set()
        score = subscore = 0
        for u in range(b):
            if u in seen:
                continue
            v, length, internal = u, 0, 0
            while v not in seen:
                seen.update((v, mate[v]))
                length += 1
                internal += max(v,mate[v]) < b
                v = (mate[v]+b) % (2*b)
            score += length**2
            subscore += 16*internal**2
        key = tuple((a,c) for a,c in edges if a >= b)
        counts[key] += 1
        sums[key] += score
        restricted[key] += subscore
        values[edges] = score
    for key, count in counts.items():
        j = len(key)
        assert 3*restricted[key] == count*16*j*(2*j+1)
    assert 3*sum(sums.values()) == len(values)*b*(2*b+1)
    full = sum(Fraction(v*v, counts[key]) for key,v in sums.items())
    small = Fraction()
    while values:
        edges = next(iter(values))
        orbit = {tuple(sorted((min(t[x],t[y]),max(t[x],t[y]))
                              for x,y in edges)) for t in group}
        small += Fraction(sum(values.pop(pair) for pair in orbit)**2, len(orbit))
    total = sum(counts.values())
    assert 0 <= (small-full)/(total*b**4) <= Fraction(2,b)
    return total


def check_sign(b):
    count = Counter()
    signed = Counter()
    for p in permutations(range(b)):
        v = p[0]
        while v > 1:
            v = p[v]
        count[v] += 1
        signed[v] += (-1)**sum(y < x for i,x in enumerate(p) for y in p[i+1:])
    for v in (0,1):
        assert signed[v]*b*(b-1) == (-1)**(b+v)*2*count[v]
    return sum(count.values())


if __name__ == "__main__":
    print("Matching tests:", sum(check_bridges(b) for b in (2,4,6)))
    print("Sign tests:", sum(check_sign(b) for b in range(2,9)))
