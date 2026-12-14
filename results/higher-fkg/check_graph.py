"""Exact checks of the higher FKG graph inequality. Standard Python 3.10+."""

from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial


def partitions(n):
    yield from build(list(range(n)))


def build(labels):
    if not labels:
        yield ()
        return
    v = labels[-1]
    for state in build(labels[:-1]):
        yield state + ((v,),)
        for i, b in enumerate(state):
            yield state[:i] + (b + (v,),) + state[i+1:]


@cache
def masks(m, edges):
    # Direct permutation sum. Within each block count successful
    # assignments by the subset of vertices that are one.
    labels = {i for e in edges for i in e}
    return tuple(sum(1 << v for v in ones)
                 for k in range(len(labels)+1)
                 for ones in combinations(labels, k)
                 if all(any(v in ones for v in e) for e in edges))


def polynomial(m, edges):
    deg = tuple(sum(v in e for e in edges) for v in range(m))
    shift = max(deg).bit_length()
    base = 1 << shift
    step = [base**v for v in range(m)]
    weight = {mask: sum(step[v] for v in range(m) if mask & (1 << v))
              for mask in range(1 << m)}
    out = {}
    for blocks in partitions(len(edges)):
        mult = (-1)**(len(blocks)-1)
        factors = []
        used = [0]*m
        for b in blocks:
            mult *= factorial(len(b)-1)
            sub = tuple(edges[i] for i in b)
            factors.append(tuple(weight[t] for t in masks(m, sub)))
            for v in {i for e in sub for i in e}:
                used[v] += 1
        for v in range(m):
            factors.extend([(0, step[v])] * (deg[v]-used[v]))
        for tup in product(*factors):
            k = sum(tup)
            out[k] = out.get(k, 0) + mult
    return out


def check_graphs():
    count = entries = 0
    for m in (2, 3, 4):
        universe = list(combinations(range(m), 2))
        for n in range(1, 6):
            for edges in combinations_with_replacement(universe, n):
                if len({v for e in edges for v in e}) < m:
                    continue
                coeffs = polynomial(m, edges)
                assert min(coeffs.values()) >= 0
                entries += len(coeffs)
                count += 1
    # Also try a graph of minimum degree three, outside the theorem.
    clique = polynomial(4, tuple(combinations(range(4), 2)))
    assert min(clique.values()) >= 0
    print(count, "graphs,", entries, "coefficients plus K4", len(clique))


def check_identity():
    # The identity also holds for general events. Work over independent
    # formal test values using a grid of integers, including negatives.
    count = 0
    for h, a, b, c, v, w in product(range(-1, 3), repeat=6):
        for p, q in ((0, 1), (1, 0), (2, 3)):
            lhs = (p+q)*(q*v+p*w)-(q*a+p*h)*(q*b+p*h)
            rhs = (q*q*(v-a*b)+p*(p+q)*(w-h*h)
                   + p*q*(v-h*c+h*(h-a-b+c)))
            assert lhs == rhs
            count += 1
    print(count, "switch identities")


if __name__ == "__main__":
    check_identity()
    check_graphs()
