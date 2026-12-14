"""Exact two-copy correlation checks on finite port systems."""
from itertools import combinations, product
from math import gcd


def multiply(items):
    answer = 1
    for item in items:
        answer *= item
    return answer


def check(degrees, edges):
    ports = list(range(sum(degrees)))
    free = set(ports)
    for i, j, a, b in edges:
        assert 0 <= a <= b and b > 0
        free.remove(i)
        free.remove(j)
    blocks, start = [], 0
    for d in degrees:
        blocks.append(list(combinations(ports[start:start+d], d//2)))
        start += d
    sets = [frozenset(s) for k in range(0, len(free)+1, 2)
            for s in combinations(sorted(free), k)]
    mass = dict.fromkeys(sets, 0)
    for plus in product(*blocks):
        positive = set(sum(plus, ()))
        sign = [1 if x in positive else -1 for x in ports]
        weight = multiply(b - a*sign[i]*sign[j] for i, j, a, b in edges)
        for s in sets:
            mass[s] += (-1)**(len(s)//2) * weight * multiply(sign[i] for i in s)
    z = mass[frozenset()]
    assert z > 0 and all(0 <= a <= z for a in mass.values())
    checks = 0
    for a, b in combinations(sets[1:], 2):
        if not a & b:
            assert z*mass[a | b] >= mass[a]*mass[b]
            checks += 1
    return checks, mass, z


if __name__ == "__main__":
    total, cases = 0, 0
    for degrees, pairs in [
        ([4,4], [(3,4)]),
        ([4,4,4], [(2,4),(3,5),(6,8),(7,10)]),
        ([6,4,2], [(0,1),(2,6),(3,10)]),
        ([4,4,4], [(1,4),(7,8),(10,3)]),
        ([4,4,4,4], [(0,4),(1,8),(2,12),(5,9),(6,13),(10,14)]),
        ([4,4,4,4], [(1,4),(5,8),(9,12),(13,0)])
    ]:
        for weights in product([(0,1),(2,3),(1,1)], repeat=len(pairs)):
            count, m, z = check(degrees,
                                [(i,j,a,b) for (i,j),(a,b) in zip(pairs,weights)])
            total += count
            cases += 1
    print(cases, "weighted systems,", total, "disjoint even-set checks")
    _, m, z = check([4,4], [(3,4,1,1)])
    i, j, k, l = 0, 1, 5, 6
    lhs = m[frozenset([i,j,k,l])] * z
    rhs = sum(m[frozenset([i,x])]*m[frozenset([y,w])]
              for x,y,w in [(j,k,l),(k,j,l),(l,j,k)])
    g = gcd(gcd(lhs, rhs), z*z)
    print("Four-point numerator and three-product sum:", lhs//g, rhs//g,
          "over", z*z//g)
    assert lhs*81 == z*z*9 and rhs*81 == z*z*11
