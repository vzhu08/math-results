"""Exact integration of the reflected heat resolvent in the limit law."""
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod


def cycle(word):
    m = len(word)
    ans = 0
    for order in permutations(range(m)):
        # Coordinates are absolute values, in increasing order.
        # Write each coordinate as a sum of nonnegative successive gaps.
        poly = {(0,)*m: 1}
        for rank, vertex in enumerate(order):
            for _ in range(word[vertex]):
                tmp = {}
                for powers, n in poly.items():
                    for j in range(rank+1):
                        mon = tuple(p+(k == j) for k, p in enumerate(powers))
                        tmp[mon] = tmp.get(mon, 0)+n
                poly = tmp

        for signs in product((-1, 1), repeat=m):
            rates = []
            for j in range(m):
                # Unit j-th gap with all other gaps zero.
                x = [signs[i] if i in order[j:] else 0 for i in range(m)]
                a = sum(abs(u-v) for u, v in zip(x, x[1:]+[-x[0]]))
                assert a > 0
                rates.append(a)
            ans += sum(n*prod(Fraction(factorial(p), a**(p+1)) for p, a in zip(powers, rates))
                       for powers, n in poly.items())
    return ans


def moment(word):
    d = len(word)+sum(word)//2
    assert sum(word) % 2 == 0
    # All words here have identical exponents after the first vertex.
    assert len(set(word[1:])) <= 1
    integral = cycle(word)
    value = 2*factorial(len(word)-1)*integral/(2**d*factorial(d-1))
    print(word, "cycle", integral, "moment", value)
    return value


if __name__ == "__main__":
    a, b = moment([2]), moment([1, 1])
    aa, ab, bb = moment([2, 2]), moment([2, 1, 1]), moment([1, 1, 1, 1])
    mu = 2*a-b
    second = 4*aa-4*ab+bb
    var = second-mu*mu
    print("mean", mu, "second", second, "variance", var)
    assert mu == Fraction(5, 16)
    assert var == Fraction(467, 7680)
