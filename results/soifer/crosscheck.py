"""Compare the polynomial system with independent chord clipping using exact samples."""

from itertools import permutations
from random import Random

import z3 as Z

from allchords import query, rat
from check import family
from soifer import Q, det, edges, normalize, section, sub


def test(p, i, j, samples):
    poly = p[i:] + p[:i]
    k = (j - i) % len(poly)
    q, u, w, s = query(poly, k)
    cond = Z.And(list(q.assertions()))

    def pt(j, t):
        return tuple(x + t * (y - x) for x, y in zip(poly[j], poly[(j + 1) % len(p)]))

    for a, b, d in samples:
        E, C = pt(0, a), pt(k, b)
        U = sub(C, E)
        if any(det(U, sub(y, x)) == 0 for x, y in edges(p)):
            continue
        linear = normalize(poly, U, det(U, E))
        geo = False
        if linear and min(y for _, y in linear[0]) < -d:
            f, _ = linear
            l, r = section(f, Q(1))
            A, B = section(f, -d)
            geo = d * (min(B, d * (1 - l)) - max(A, 1 - d * r)) > 1
        algebra = Z.simplify(Z.substitute(cond, (u, rat(a)), (w, rat(b)), (s, rat(d))))
        assert Z.is_true(algebra) or Z.is_false(algebra)
        assert Z.is_true(algebra) == geo, (i, j, E, C, d, geo)
        yield geo


def run():
    r = Random(1077)
    outcomes = []
    for p in [
        [(0, 0), (4, 0), (8, 4), (5, 6), (0, 4)],
        [(0, 0), (7, 0), (12, 7), (8, 11), (0, 7)],
        [(0, 0), (5, 0), (9, 5), (6, 8), (0, 5)],
        [(0, 0), (1, 0), (1, 1), (0, 1)],
    ]:
        for i, j in permutations(range(len(p)), 2):
            samples = (
                (Q(r.randint(1, 99), 100), Q(r.randint(1, 99), 100),
                 Q(r.randint(1619, 1999), 1000))
                for _ in range(20)
            )
            outcomes.extend(test(p, i, j, samples))
    for k in range(33, 40):
        a = Q(k, 20)
        s0 = 4 * a / (a + 2)
        for m in range(3):
            p = family(a, 1 + (a - 1/a - 1) * Q(m, 2))
            samples = (
                (Q(r.randint(1, 10), 10000), 1 - Q(r.randint(1, 10), 10000),
                 s0 - Q(r.randint(-20, 100), 1000))
                for _ in range(20)
            )
            outcomes.extend(test(p, 4, 1, samples))
    print(len(outcomes), "comparisons,", sum(outcomes), "positive")
    assert 0 < sum(outcomes) < len(outcomes)


if __name__ == "__main__":
    run()
