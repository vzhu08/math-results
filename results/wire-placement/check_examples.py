"""Exact checks for two three-wire placements. Python 3.7+, no extra packages."""

from fractions import Fraction as F
from itertools import combinations, product


# Oblique scaling: a coordinate (u, v) means (sqrt(3)*u, v).
P = [(F(1, 2), F(1, 2)), (-F(1, 2), F(1, 2)), (F(0), F(-1))]


def scale(r, x):
    return r * x[0], r * x[1]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def squared(x, y=(0, 0)):
    return 3 * (x[0] - y[0]) ** 2 + (x[1] - y[1]) ** 2


def rotate(x):
    return -(x[0] + x[1]) / 2, (3 * x[0] - x[1]) / 2


def check_shift():
    # rho=1. Centers are sqrt(3)/6 times a positive quarter turn.
    m = [(-v / 6, u / 2) for u, v in P]
    X = [add(c, p) for c, p in zip(m, P)]
    Y = [add(c, scale(-1, p)) for c, p in zip(m, P)]
    assert all(squared(x, y) == 4 for x, y in zip(X, Y))
    assert max(squared(x, y) for x, y in combinations(X + Y, 2)) == 4
    polygon = [X[0], Y[2], X[1], Y[0], X[2], Y[1]]
    sides = [squared(x, y) for x, y in zip(polygon, polygon[1:] + polygon[:1])]
    assert sorted(sides) == [F(1, 4)] * 3 + [F(9, 4)] * 3
    plus, minus = (F(1, 6), 0), (-F(1, 2), 0)
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        assert m[k] == plus
        assert squared(X[k], plus) == squared(Y[k], plus) == 1
        # The four crossed spokes plus hub link total 2*sqrt(3).
        edges = [(X[i], plus), (Y[i], minus), (Y[j], plus), (X[j], minus)]
        lengths = sorted(squared(x, y) / 3 for x, y in edges)
        assert lengths == [F(1, 36)] * 2 + [F(1, 4)] * 2
        assert squared(plus, minus) / 3 == F(4, 9)
        plus, minus = rotate(plus), rotate(minus)
    print("Cyclic placement: width 3, raw saving 4 - 2 sqrt(3) at rho = 1.")


def upper(x, y):
    """Upper bound the distance by a rational via binary search."""
    lo, hi = 0, 4000
    target = squared(x, y) * 10**6
    assert hi**2 >= target
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**2 >= target:
            hi = mid
        else:
            lo = mid
    return F(hi, 1000)


def check_six():
    # Three unit wires, both signs per edge, either side for the uncut pair.
    rho = F(2, 7)
    costs = []
    for (i, j), sign, side in product(combinations(range(3), 2), (-1, 1), (-1, 1)):
        k = 3 - i - j
        v = add(P[i], scale(sign, P[j]))
        h = scale(F(3, 8) if sign == 1 else F(1, 4), v)
        link = squared(h, scale(-1, h))
        crossed = [squared(P[i], h), squared(P[j], scale(sign, h))]
        free = [squared(scale(t, P[k]), scale(side, h)) for t in (-1, 1)]
        if sign == 1:
            assert link == F(3, 4) ** 2 and crossed == [F(7, 8) ** 2] * 2
            assert sorted(free) == [F(5, 8) ** 2, F(11, 8) ** 2]
        cost = rho * upper(h, scale(-1, h))
        cost += 2 * (upper(P[i], h) + upper(P[j], scale(sign, h)))
        cost += sum(upper(scale(t, P[k]), scale(side, h)) for t in (-1, 1))
        costs.append(cost)
    assert max(costs) == 6 - F(2, 7)
    print("Six branches: 12 routings, maximum cost 40/7, normalized saving 2/21.")


def check_floor():
    # k=2^42, B=Q=1, n=1024. Six branches, log_2 6 < 3.
    # Under epsilon <= 1 - 2^-36, epsilon^k <= exp(-64) < 2^-64.
    k = 2**42
    gap = 94
    assert F(2, 21) * 1024 - 3 > gap
    L = gap - 42
    assert k * F(1, 2**36) == 64
    # t=1/(1+k) > 2^-43. The bracket exceeds (L-44) log 2 - 1.
    lower = F(1, 2**43) * ((L - 44) * F(1, 2) - 1)
    upper_bound = 3 * L * F(1, 2**64)
    assert lower > upper_bound
    print("Conditional on the entropy inequality, epsilon > 1 - 2^-36.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required.")
    check_shift()
    check_six()
    check_floor()
