"""Exact coefficient check for Aboud, Belbachir and Luque, Conjecture 4.4.

Run with Python 3.8 or later. No third-party packages are needed.
Indices in TYPES are one-based, as in the paper.
"""
from collections import defaultdict
from itertools import combinations, permutations
from math import factorial

TYPES = (
    "1234", "1234", "1234", "2348", "1245", "3458", "1468", "1256",
    "2467", "1378", "1357", "3567", "2678", "5678", "5678", "5678",
)
FAMILIES = "12345678"
# A base-four digit is the exponent of x[r,s]. Each target digit is two.
ONES = sum(4**i for i in range(32))
TARGET = 2 * ONES


def require(ok):
    if not ok:
        raise ValueError("coefficient certificate failed")


def inversions(seq):
    return sum(a > b for a, b in combinations(seq, 2))


def terms(columns):
    for perm in permutations(columns):
        code = sum(4**(8*r + int(s) - 1) for r, s in enumerate(perm))
        yield code, (-1)**inversions(perm)


def expand(types):
    """Multiply the determinants, retaining only exponents at most two."""
    poly = {0: 1}
    sizes = []
    for columns in types:
        new = defaultdict(int)
        for mask, sign in terms(columns):
            for code, value in poly.items():
                total = code + mask
                # Each old digit is <= 2. Adding a 0 or 1 cannot carry.
                # The two bits in a digit are both set precisely at 3.
                if not (total & (total >> 1) & ONES):
                    new[total] += sign * value
        poly = {e: v for e, v in new.items() if v}
        sizes.append(len(poly))
    return poly, sizes


def minor(types):
    require(len(types) == 16)
    for t in types:
        require(len(t) == 4 and "".join(sorted(set(t))) == t and set(t) <= set(FAMILIES))
    rows = [[a for a, t in enumerate(types, 1) if s in t] for s in FAMILIES]
    require(all(len(row) == 8 for row in rows))
    shuffle = inversions([a for row in rows for a in row])
    laplace = sum(a - j for row in rows for j, a in enumerate(row, 1))
    left, u = expand(types[:8])
    right, v = expand(types[8:][::-1])
    # Subtraction is digitwise since every digit of e is at most two.
    ordered = sum(c * right.get(TARGET - e, 0) for e, c in left.items())
    value, remainder = divmod((-1)**shuffle * ordered, factorial(4))
    require(remainder == 0)
    print("left", u, "right", v)
    print("inversions", shuffle, "Laplace exponent", laplace)
    print("ordered coefficient", ordered, "minor", value)
    return value, laplace


def main():
    complement = tuple("".join(s for s in FAMILIES if s not in t) for t in TYPES)
    x, e = minor(TYPES)
    y, f = minor(complement)
    require((x, y, e, f) == (-4461480, 6167340, 256, 256))
    product = (-1)**e * x * y
    require(product < 0 < x*x and x*x != y*y)
    print("signed term", product, "first square", x*x)


if __name__ == "__main__":
    main()
