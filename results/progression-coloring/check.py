"""Exact small checks for the progression coloring. Python 3.7+, no packages."""

from itertools import combinations, product
from math import factorial


def logarithm(z, h):
    # floor of log base 1 + 1/h using rational powers
    a, b, answer = h + 1, h, 0
    while a <= b*z:
        a, b = a*(h + 1), b*h
        answer += 1
    return answer


def digit_tests(h, q):
    fact = factorial(h)
    assert q % fact == 1
    period = 4 + logarithm(2*h + 1, h)
    bounds = [0] + [logarithm(z, h) % period for z in range(1, q+1)]
    short = [(z % fact, (4*h*z)//q) for z in range(q)]
    colors = [(short[z], bounds[z+1], bounds[q-z]) for z in range(q)]
    checked = blocked = 0
    # At an index gap g the small positive lift of the step is a
    # multiple of fact/g. The bin constraint applies to g*step.
    steps = {step for g in range(1, h+1)
             for step in range(fact//g, (q-1)//(4*h*g)+1, fact//g)}
    for step in sorted(steps):
        for start in range(q):
            z = [(start+j*step) % q for j in range(h+1)]
            pairs = [(i, j) for i, j in combinations(range(h+1), 2)
                     if short[z[i]] == short[z[j]]]
            for first, second in combinations(pairs, 2):
                indices = set(first + second)
                affine = len({z[i]-i*step for i in indices}) == 1
                if all(colors[z[i]] == colors[z[j]] for i, j in (first, second)):
                    assert affine
                    checked += 1
                if not affine:
                    blocked += 1
    # Other signs are obtained by reversing the progression.
    assert checked > 0 and blocked > 0
    return checked, blocked


def norm_tests():
    count = 0
    for x, v in product(product(range(-3, 4), repeat=2), repeat=2):
        if v == (0, 0):
            continue

        def norm(j):
            return sum((a + j*b)**2 for a, b in zip(x, v))

        for i, j, k, l in combinations(range(7), 4):
            if norm(i) != norm(l) or norm(j) != norm(k):
                continue
            assert i+l == j+k
            p, r = k-j, l-i
            assert 4*(norm(i)-norm(j)) == (r*r-p*p)*sum(z*z for z in v)
            count += 1
    assert count
    return count


def scores():
    # Work in integer units of 1/w for the argument and 1/(P*w)
    # for the score. Here the piecewise linear function is exact.
    w, p = 9, 11

    def value(z):
        u = z % (p*w)
        return min(u, (p-1)*(p*w-u))

    def near(z):
        u = z % (p*w)
        return u >= (p-2)*w or u <= w

    rising = 0
    for z in range(p*w):
        assert sum(near(z-s*w) for s in range(p)) <= 4
        for delta in range(w+1):
            change = value(z+delta) - value(z)
            assert abs(change) <= p*delta
            if not near(z) or not near(z+delta):
                assert change == delta
                rising += 1
    return rising


def unequal_radii():
    # Each unit is 1/(32*m) of a period. Test the shift rule for
    # all multisets of m points, then the no-wrap implication at
    # either endpoint for all possible choices of that shift.
    from itertools import combinations_with_replacement
    m = 3
    period = 32*m
    grid = range(0, period, 4)
    dist = [min(j, period-j) for j in range(period)]
    unit = factorial(period//2)
    cost = [period*unit//max(t, 1) for t in dist]
    # Rotating the whole multiset by a grid spacing preserves costs.
    families = 0
    for first in range(4):
        for rest in combinations_with_replacement(range(first, period), m-1):
            points = (first,) + rest
            choices = []
            for s in grid:
                offsets = [(z-s) % period for z in points]
                if min(dist[z] for z in offsets) <= 2:
                    continue
                choices.append(sum(cost[z] for z in offsets))
            assert len(choices) >= 6*m
            assert min(choices) <= 16*m*unit
            families += 1
    tests = 0
    for s, a in product(grid, range(period)):
        for step in range(1, period//8+1):
            x, y = (a-s) % period, (a+step-s) % period
            if 4*step <= max(dist[x], dist[y]):
                assert y-x == step
                tests += 1
    return families, tests


def orientation():
    # Binary scores, two different tests. Each left or right list
    # selects at most two of the four available positions. Check
    # bad-list exclusion and detection on all compatible pairs.
    n = 6
    positions = set(range(n))
    small = [set(a) for a in combinations(range(n), 2)]
    large = [positions-a for a in small]
    checked = two_tests = 0
    for x, y in product(small, large):
        # At the two tests, each object's score is a binary vector.
        # For one array of scores, a left list at x tests its zeros,
        # and a right list at y tests its ones, using threshold 1/2.
        for a in combinations(sorted(positions-x), 2):
            for b in combinations(sorted(y), 2):
                for xx, yy in ((x, y), (set(reversed_order(x)), set(reversed_order(y)))):
                    right_bad_at_x = set(b) <= xx
                    left_bad_at_y = set(a).isdisjoint(yy)
                    for win in (False, True):
                        if (right_bad_at_x and not win) or (left_bad_at_y and win):
                            continue
                        assert not left_bad_at_y or not right_bad_at_x
                        assert (set(a) & (yy-x)) or (set(b) & (y-xx))
                        checked += 1
                        two_tests += (xx != x or yy != y)
    return checked, two_tests


def reversed_order(s):
    return (5-i for i in s)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for H, base in ((3, 601), (4, 2401), (5, 12001)):
        print("Span, affine cases, wraps excluded", H, *digit_tests(H, base))
    print("Squared norm identities", norm_tests())
    print("Rising increments", scores())
    print("Shift multisets, no-wrap tests", *unequal_radii())
    print("Compatible edges, different tests", *orientation())
