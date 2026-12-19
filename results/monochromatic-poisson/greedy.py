"""Two-pass test statistics for monochromatic hyperedges. Python 3.7+."""
from fractions import Fraction
from itertools import combinations
from random import Random


def subsets(e):
    for k in range(2, len(e)+1):
        for s in combinations(e, k):
            yield frozenset(s)


def scan(edges, c):
    """Distinct sets of size at least two, integer c>=2. Preserve scan order."""
    w = {}
    kept, dropped = [], []
    mean, excess = Fraction(0), Fraction(0)
    for e in edges:
        q = Fraction(1, c**(len(e)-1))
        score = sum(((c-1)**len(s) + (-1)**len(s)*(c-1)) // c * w.get(s, 0)
                    for s in subsets(e))
        if score > 1:
            dropped.append(e)
        else:
            kept.append(e)
            mean += q
            excess += 2*q*score
            for s in subsets(e):
                w[s] = w.get(s, 0)+q
    return kept, dropped, mean, excess


def criterion(edges, c):
    kept, dropped, mean, excess = scan(edges, c)
    return kept, mean, excess, scan(dropped, c)[2]


def direct(edges, c):
    kept, dropped = [], []
    for e in edges:
        score = sum(Fraction(c**(len(e & f)-1)-1, c**(len(f)-1))
                    for f in kept if len(e & f) >= 2)
        (kept if score <= 1 else dropped).append(e)
    mean = sum(Fraction(1, c**(len(e)-1)) for e in kept)
    v = sum(Fraction(c**(len(e & f)-1)-1, c**(len(e)+len(f)-2))
            for e in kept for f in kept if e != f and len(e & f) >= 2)
    return kept, dropped, mean, v


def test():
    rng = Random(56113)
    possible = list(subsets(range(7)))
    total = 0
    for c in (2, 3, 4, 7, 19, 1009):
        for _ in range(55):
            edges = rng.sample(possible, rng.randrange(len(possible)+1))
            kept, outside, mean, v = direct(edges, c)
            assert criterion(edges, c) == (kept, mean, v, direct(outside,c)[2])
            assert v <= 2*mean
            total += 1
    print("Two-pass comparisons:", total)
    for c in (2, 4, 8, 16, 32):
        common_pair = [frozenset((0,1,i+2)) for i in range(c*c)]
        disjoint = [frozenset(range(3*i+2+c*c, 3*i+5+c*c)) for i in range(c*c)]
        k = 1+c*c//(c-1)
        kept, mean, v, second = criterion(common_pair + disjoint, c)
        k = min(c*c, k)
        assert len(kept) == c*c+k
        assert mean == 1+Fraction(k,c*c)
        assert v == Fraction(k*(k-1)*(c-1),c**4)
        assert second == Fraction(min(c*c-k,k),c*c)
    print("Loss-of-mean examples: 5")


if __name__ == "__main__":
    test()
