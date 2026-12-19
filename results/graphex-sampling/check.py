"""Exact checks of finite thinning, inverse rows and the matching obstruction."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial


def vertices(graph):
    mask = 0
    for edge in graph:
        mask |= edge
    return mask


def order(mask):
    return bin(mask).count("1")


@lru_cache(None)
def row(graph, a, b):
    """Return the integer kernel b^v K_(a/b), retaining labels."""
    whole = vertices(graph)
    mask = whole
    ans = {}
    while True:
        sub = tuple(e for e in graph if e & mask == e)
        w = a ** order(mask) * (b-a) ** order(whole ^ mask)
        ans[sub] = ans.get(sub, 0) + w
        if not mask:
            break
        mask = (mask - 1) & whole
    return ans


def exact(vertices_bound, r, a, b, c, d):
    # p=a/b, rho=c/d
    assert 1 + Q(c, d)**r <= 2*Q(a, b)**r
    edges = [e for e in range(1, 2**vertices_bound) if order(e) <= r]
    count = 0
    for n in range(len(edges) + 1):
        for graph in combinations(edges, n):
            v = order(vertices(graph))
            inverse = row(graph, b, a)
            norm = sum(abs(value)*c**order(vertices(h))*d**(v-order(vertices(h)))
                       for h, value in inverse.items())
            assert norm <= (a*d)**v
            result = {}
            for h, w in row(graph, a, b).items():
                scale = w*a**(v-order(vertices(h)))
                for j, t in row(h, b, a).items():
                    result[j] = result.get(j, 0) + scale*t
            assert result.pop(graph) == (a*b)**v and not any(result.values())
            count += 1
    row.cache_clear()
    return count


def choose(n, j):
    return factorial(n)//(factorial(j)*factorial(n-j))


def matching():
    count = 0
    for q in (Q(1, 4), Q(1, 2), Q(4, 5)):
        for n in range(1, 25):
            diff = [Q((-1)**j*choose(n, j), 2**(n-1)) for j in range(n+1)]
            assert sum(diff) == 0 and sum(map(abs, diff)) == 2
            for j in range(n+1):
                got = sum(diff[i]*choose(i, j)*q**j*(1-q)**(i-j)
                          for i in range(j, n+1))
                assert got == q**n*diff[j]
                count += 1
    return count


if __name__ == "__main__":
    counts = (exact(5, 1, 4, 5, 3, 5), exact(4, 2, 4, 5, 1, 2),
              exact(4, 3, 4, 5, 1, 4), exact(4, 4, 9, 10, 2, 3))
    print("Labelled rows by rank:", counts, "total", sum(counts))
    print("Matching coefficients:", matching())
