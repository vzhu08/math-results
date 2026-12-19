"""All 126 sphere moments through strength five for Scott (5.38).

Represent an antipodal line by three times the squared coordinates, coordinate signs,
and total mass. In the first orbit a common square root divides every
nonzero coordinate. In the second orbit a single extra factor sqrt(2)
can occur. We track its parity and check cancellation exactly.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial


def lines():
    for i, j in product((1, -1), repeat=2):
        yield (1, i, j, 0), (1, 1, 1, 0), Q(3, 32)
    for k, sign in product(range(3), (1, -1)):
        u = tuple(int(i == k) for i in range(3))
        yield u+(sign,), tuple(2*x for x in u)+(1,), Q(3, 32)
    yield (0, 0, 0, 1), (0, 0, 0, 3), Q(1, 16)


def rule(powers):
    degree = sum(powers)
    if degree % 2:
        return Q(0)
    result = [Q(0), Q(0)]
    for signs, nums, mass in lines():
        term = mass / 3**(degree//2)
        twos = 0
        for power, sign, num in zip(powers, signs, nums):
            term *= sign**power
            if num == 2:
                twos += power
            elif num == 3:
                term *= 3**(power//2)
        result[twos % 2] += term * 2**(twos//2)
    assert not result[1]
    return result[0]


def uniform(powers):
    if any(j % 2 for j in powers):
        return Q(0)
    # Dirichlet(1/2,1/2,1/2,1/2) for squared coordinates.
    d = sum(powers)//2
    value = Q(1, 4**d * factorial(d+1))
    for j in powers:
        value *= factorial(j)//factorial(j//2)
    return value


directions = list(lines())
assert all(sum(v) == 3 and w > 0 for _, v, w in directions)
assert len({tuple(s*n for s, n in zip(signs, v))
            for signs, v, _ in directions}) == 11
assert all(next(s for s in signs if s) == 1 for signs, _, _ in directions)
count = 0
for exponents in product(range(6), repeat=4):
    if sum(exponents) <= 5:
        assert rule(exponents) == uniform(exponents), exponents
        count += 1
assert count == 126
print("11 distinct lines, 22 positive nodes, all 126 exact moments passed.")
