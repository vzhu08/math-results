"""Check the greedy forest expansion as a multivariate polynomial on all 5-vertex graphs."""
from collections import Counter
from itertools import combinations, product


def subsets(edges):
    return (u for k in range(len(edges)+1) for u in combinations(edges, k))


def split(edges, selected):
    comps = [1 << i for i in range(5)]
    forest, extra = [], []
    for e in edges:
        i, j = e
        if comps[i] == comps[j]:
            extra.append(e)
        elif e in selected:
            a, b = comps[i], comps[j]
            comps = [a | b if x == a or x == b else x for x in comps]
            forest.append(e)
    return tuple(forest), tuple(extra)


def expand(edges, colors):
    hist = Counter()
    for f in subsets(edges):
        chosen, extra = split(edges, f)
        if f != chosen:
            continue
        ways = colors**(5-len(f))
        for u in subsets(f):
            term = tuple(sorted(u+extra))
            hist[term] += ways * (-1)**(len(f)-len(u))
    return {e: x for e, x in hist.items() if x}


def brute(edges, colors):
    return Counter(tuple(e for e in edges if a[e[0]] == a[e[1]])
                   for a in product(range(colors), repeat=5))


def test():
    total = 0
    for edges in subsets(tuple(combinations(range(5), 2))):
        for c in (2, 3):
            assert expand(edges, c) == brute(edges, c)
            total += 1
    print("Matched labeled edge histograms:", total)


if __name__ == '__main__':
    test()
