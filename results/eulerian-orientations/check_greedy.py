"""Enumerate uniform partial matchings to check the identities in GREEDY.md."""
from collections import Counter
from fractions import Fraction


def partial(ports):
    if not ports:
        yield ()
        return
    first = ports[0]
    yield from partial(ports[1:])
    for i, y in enumerate(ports[1:], 1):
        for rest in partial(ports[1:i] + ports[i+1:]):
            yield ((first, y),) + rest


def components(m, edges):
    # The prescribed local matching pairs i with i xor 1.
    partner = {}
    for a, b in edges:
        partner[a], partner[b] = b, a
    paths = []
    seen = set()
    closed = 0
    for x in sorted(range(2*m), key=partner.__contains__):
        if x in seen:
            continue
        v, length = x, 0
        while v not in seen:
            seen.update((v, v ^ 1))
            if v ^ 1 not in partner:
                paths.append((x, v ^ 1, length))
                break
            v = partner[v ^ 1]
            length += 1
        else:
            closed += 1
    assert len(paths) == m-len(edges)
    return closed, paths


def distance(edges, n, d):
    dist = [[0 if i == j else n for j in range(n)] for i in range(n)]
    for u, v in edges:
        i, j = u//d, v//d
        if i != j:
            dist[i][j] = dist[j][i] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                dist[i][j] = min(dist[i][j], dist[i][k]+dist[k][j])
    return dist


def check(m):
    counts, starts, moments = Counter(), Counter(), Counter()
    for edges in partial(tuple(range(2*m))):
        k = m-len(edges)
        y, paths = components(m, edges)
        counts[k] += 1
        moments[k] += 2**y
        for a, b, length in paths:
            if m <= 4:
                assert components(m, edges+((a,b),))[0] == y+1
            for g in range(1, length+1):
                starts[k,g] += 1
        if m == 6 and k:
            dist = distance(edges, 3, 4)
            for g in (1,2,3):
                closable = sum(dist[a//4][b//4] >= g for a,b,_ in paths)
                assert closable <= sum(length >= g for _,_,length in paths)
    for k in range(1, m+1):
        prob = Fraction(1)
        for g in range(1, m+1):
            prob *= Fraction(max(0, 2*(m-k-g+1)), 2*m-2*g+1)
            assert starts[k,g] == counts[k]*k*prob
        before = Fraction(moments[k], counts[k])
        after = Fraction(moments[k-1], counts[k-1])
        assert after == before*Fraction(2*k, 2*k-1)
    return sum(counts.values())


if __name__ == "__main__":
    print("Uniform partial matchings checked:", sum(check(m) for m in range(1,7)))
