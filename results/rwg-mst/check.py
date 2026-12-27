"""Exact checks for the conditional minimum spanning tree identities."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def choose(n, j):
    return factorial(n) // (factorial(j) * factorial(n-j))


def kernel(i, j, q, root=False):
    return choose(i-root, j-root) * q**(j*(i-j))


def apply(v, q, root=False):
    return [0] + [sum(kernel(i, j, q, root) * v[j] for j in range(1, i+1))
                  for i in range(1, len(v))]


def inverse(v, q, root=False):
    # Literal finite inverse, independently of forward substitution.
    term = v
    result = v
    for _ in range(len(v)-2):
        term = [a-b for a, b in zip(term, apply(term, q, root))]
        result = [a+b for a, b in zip(result, term)]
    return result


def mean(n, qs):
    d = []
    for q in qs:
        connected = inverse([0] + [1]*n, q, True)
        d.append(apply(connected, q))
    forest = [sum(row[i] - d[-1][i] for row in d[:-1]) for i in range(n+1)]
    numerator = inverse(forest, qs[-1])[n]
    return connected[n], Q(numerator, connected[n])


def history(n, qs, zs):
    p = [1]*(n+1)
    for t, q in enumerate(qs):
        h = [0]
        for i in range(1, n+1):
            h.append(p[i] - sum(kernel(i, j, q, True)*h[j]*p[i-j]
                                for j in range(1, i)))
        if t < len(zs):
            p = [1]
            for i in range(1, n+1):
                p.append(zs[t]*sum(kernel(i, j, q, True)*h[j]*p[i-j]
                                   for j in range(1, i+1)))
    return h[n]


def normalized(n, qs, zs):
    u = [1]*(n+1)
    prefix = 1
    for t, q in enumerate(qs):
        v = [0]
        for i in range(1, n+1):
            v.append(u[i] - sum(kernel(i, j, q, True)*v[j]*prefix*u[i-j]
                                for j in range(1, i)))
        if t < len(zs):
            prefix *= zs[t]
            u = [1]
            for i in range(1, n+1):
                u.append(v[i] + sum(kernel(i, j, q, True)*v[j]*prefix*u[i-j]
                                    for j in range(1, i)))
    return v[n]


def enumerate_graphs(n, masses, zs):
    # Independent Prim calculation and transitive closure for each threshold.
    edges = list(combinations(range(n), 2))
    prob = cost = value = 0
    choices = [i for i, mass in enumerate(masses) if mass]
    for assignment in product(choices, repeat=len(edges)):
        adj = [[0]*n for _ in range(n)]
        weight = 1
        for (i, j), w in zip(edges, assignment):
            adj[i][j] = adj[j][i] = w
            weight *= masses[w]
        seen = {0}
        total = 0
        while len(seen) < n:
            pair = min(((adj[i][j], j) for i in seen for j in range(n)
                        if j not in seen and adj[i][j]), default=None)
            if pair is None:
                break
            total += pair[0]
            seen.add(pair[1])
        if len(seen) < n:
            continue
        prob += weight
        cost += weight * total
        marked = weight
        for t, z in enumerate(zs):
            reach = [{i} | {j for j in range(n) if 0 < adj[i][j] <= t}
                     for i in range(n)]
            for k in range(n):
                for row in reach:
                    if k in row:
                        row.update(reach[k])
            marked *= z**(sum(min(row) == i for i, row in enumerate(reach)) - 1)
        value += marked
    return prob, cost/prob, value


if __name__ == "__main__":
    cases = [(1, [1, 0]), (2, [0, 1]), (4, [4, 1]), (5, [0, 1, 1]),
             (4, [2, 1, 1, 1]), (4, [4, 1, 1]), (4, [1, 2, 0, 4])]
    for n, counts in cases:
        masses = [Q(x, sum(counts)) for x in counts]  # absence, 1, ..., K
        qs = [1-sum(masses[1:t+1]) for t in range(len(masses))]
        zs = [2, 3, 5][:len(masses)-1]
        exact = (*mean(n, qs), normalized(n, qs, zs))
        assert exact == enumerate_graphs(n, masses, zs)
        unshifted = exact[2]
        for marker in zs:
            unshifted *= marker
        assert history(n, qs, zs) == unshifted
        zs[-1] = 0
        assert normalized(n, qs, zs) == enumerate_graphs(n, masses, zs)[2]
        print(n, counts, *exact)
    print("HW19", *mean(10, [1-Q(t, 50) for t in range(11)]))
