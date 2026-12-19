"""Independent finite checks of the monochromatic-edge estimates, Python >=3.7."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def evaluate(edges, colors):
    vertices = sorted(set().union(*edges))
    n = len(vertices)
    q = [Q(1, colors**(len(e)-1)) for e in edges]
    d = {v: sum(p for p, e in zip(q, edges) if v in e) for v in vertices}
    w = defaultdict(Q)
    for e, p in zip(edges, q):
        for pair in combinations(sorted(e), 2):
            w[pair] += p
    a = sum(d.values())
    base = sum(x*x for x in q)
    cov = sum(q[i]*q[j]*(colors**(len(e & f)-1)-1)
              for i, e in enumerate(edges) for j, f in enumerate(edges)
              if e != f and len(e & f) >= 2)
    sq = sum(x*x for x in w.values())
    r = max(map(len, edges))
    assert sq <= r*(r-1)//2 * (base + Q(cov, colors-1))
    # Compare the complete conditional law and measure the coupling cost.
    def field(x):
        return tuple(int(len({x[v] for v in edge}) == 1) for edge in edges)
    original = Counter()
    coupled = [Counter() for e in edges]
    costs = [0 for e in edges]
    anchor = [max(sorted(e), key=d.get) for e in edges]
    for x in product(range(colors), repeat=n):
        bits = field(x)
        original[bits] += 1
        for i, edge in enumerate(edges):
            y = list(x)
            for v in edge:
                y[v] = x[anchor[i]]
            after = field(y)
            coupled[i][after] += 1
            costs[i] += sum(u != v for j, (u, v) in enumerate(zip(bits, after)) if i != j)
    size = colors**n
    for i, cond in enumerate(coupled):
        assert {b: v*q[i] for b, v in cond.items()} == {b: v for b, v in original.items() if b[i]}
    mean = sum(q)
    var = sum(count*(sum(bits)-mean)**2 for bits, count in original.items())/size
    assert var == mean-base+cov
    cost = sum(p*k for p, k in zip(q, costs))/size
    assert max(0, cost-3*cov)**2 <= 2*a*a*sq
    return size


def nested(c, h):
    # c disjoint pairs, h private extensions per pair and c^2-ch isolated triples.
    p0 = (1-Q(1,c))**c
    p00 = p0 * (1-Q(1,c*c))**(c*c-c*h)
    v2 = Q(h*(h-1)*(c-1), c**3)
    assert v2 == c*h*(h-1)*(Q(1,c**3)-Q(1,c**4))
    # e^2 below is bounded below using a finite positive series.
    assert (p00 * sum(Q(2**i, factorial(i)) for i in range(20))-1) > Q(h, 2*c)


if __name__ == '__main__':
    examples = [
        [{0,1}, {1,2}, {0,2}],
        [{0,1,2}, {1,2,3}, {2,3,4}, {3,4,0}, {4,0,1}],
        [{0,1}, {0,1,2}, {0,1,3}, {1,2,4}, {2,3,4,5}],
        [{0,1,2}, {2,3,4}, {4,5,6}, {6,0,3}],
        [{0,1,2,3}, {0,1,2,4}, {0,3,5}, {1,3,5}, {1,2,4}],
    ]
    print("Colorings:", sum(evaluate(h,c) for h in examples for c in (2,3,4)))
    for c,h in [(16,8), (25,11), (64,22)]:
        nested(c,h)
    print("Nested examples: 3")
