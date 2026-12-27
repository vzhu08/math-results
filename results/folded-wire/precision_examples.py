"""Exact small cases for the simultaneous integer-power construction.

The integers grow very rapidly. These are mathematical checks, with no
claim of feasible implementation at the asymptotic precision scales.
"""

from itertools import product
from math import gcd


def weights(capacities):
    place = 1
    for bound in capacities:
        yield place
        place *= bound + 1


def test_box(capacities, modulus, base):
    """Every pair of mixed-radix digits, including zero-place capacities."""
    w = list(weights(capacities))
    top = sum(v * c for v, c in zip(w, capacities))
    digits = list(product(*(range(c + 1) for c in capacities)))
    assert len(digits) == top + 1
    assert base % modulus == 0 and modulus >= 2
    powers = [base**i for i in range(2 * top + 1)]
    checked = 0
    for h in (base ** (2 * top + 3), base ** (2 * top + 3) + base**top - 1):
        p = h // powers[top]
        for a, b in product(digits, repeat=2):
            f = sum(v * (x + c - y) for v, c, x, y in zip(w, capacities, a, b))
            assert 0 <= f <= 2 * top
            assert (f == top) == (a == b)
            correction = -powers[f - top] if f > top else 0
            assert correction % modulus == 0
            residual = p * powers[f] + h * correction - h * int(a == b)
            assert base * abs(residual) <= h
            checked += 1
    return checked


def test_spheres():
    """Whole base-three digit shells with the same squared norm."""
    cases = 0
    for arity in range(2, 6):
        radix = (arity - 1) * 3
        for norm in range(13):
            codes = [
                x + radix * y + radix**2 * z
                for x, y, z in product(range(3), repeat=3)
                if x * x + y * y + z * z == norm
            ]
            for values in product(codes, repeat=arity):
                equal = sum(values[:-1]) == (arity - 1) * values[-1]
                assert equal == (len(set(values)) == 1)
                cases += 1
    return cases


def test_two_labels():
    """One global and one skipped label on three sites.

    The first runs over four values split into two pairs. The other has
    five values in groups of sizes 2, 2, 1. Split the latter into two
    batches of groups. The residual stored names are just parity bits.
    """
    modulus = 6
    base = 600
    # Both batch tests use the same capacities, even for a short batch.
    # Test x0+x1=2*x2 for binary group digits, and y0=y2.
    # f = x0+x1+2(1-x2) + 3(y0+1-y2). Thus U=5.
    top = 5
    h = base ** (2 * (top + 1) + 1) + base**top - 1
    assert gcd(h, modulus) == 1
    p = h // base**top
    total = diagonal = active = squared = 0
    for x0, x1, x2 in product(range(4), repeat=3):
        for y0, y2 in product(range(5), repeat=2):
            target = int(x0 == x1 == x2 and y0 == y2)
            total += 1
            diagonal += target
            output = correction = selected = 0
            for batch in (0, 1):
                if y0 // 4 != batch or y2 // 4 != batch:
                    continue
                if not (x0 % 2 == x1 % 2 == x2 % 2 and y0 % 2 == y2 % 2):
                    continue
                selected += 1
                left = x0 // 2 + 3 * ((y0 // 2) % 2)
                middle = x1 // 2
                right = 2 * (1 - x2 // 2) + 3 * (1 - ((y2 // 2) % 2))
                f = left + middle + right
                output += p * base**left * base**middle * base**right
                if f > top:
                    correction -= base ** (f - top)
            assert selected <= 1 and correction % modulus == 0
            active += selected
            residual = h * (target - correction) - output
            assert base * abs(residual) <= h
            squared += residual * residual
    assert total == 1600 and diagonal == 20 and active == 144
    assert 0 < squared * base**2 <= active * h**2
    return total, diagonal, active


if __name__ == "__main__":
    print("Equal-norm digit tuples", test_spheres())
    boxes = [(), (0,), (2,), (0, 1, 2), (1, 2, 3), (4, 3, 1)]
    print("Integer power entries", sum(test_box(c, m, 3 * m) for c in boxes for m in (2, 6, 11)))
    print("Three sites, total, diagonal, selected", *test_two_labels())
