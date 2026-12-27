"""Exact tests for the truncated polynomial argument of Section 7."""
from fractions import Fraction
from itertools import product
from math import gcd


def carries(m, h):
    """Test every reduced monomial in this quotient."""
    F = sum(m // gcd(j, m) for j in range(1, m+1))
    W = sum(m // v for v in h)
    seen = set()
    total = killed = 0
    for q in product(*(range(v) for v in (m,) + h[1:])):
        total += 1
        residue = [0]*len(h)
        carry = 0
        for i in range(len(h)-1, 0, -1):
            amount = carry + 1 + q[i]
            residue[i] = amount % h[i]
            carry = amount - residue[i]
        residue[0] = carry + 1 + q[0]
        if residue[0] >= m:
            killed += 1
            assert W + m*sum(q) >= F
        else:
            assert sum(residue) == len(h)+sum(q)
            assert tuple(residue) not in seen
            seen.add(tuple(residue))
    return total, killed


def power_checks():
    count = killed = cases = 0
    for p, r in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)]:
        m = p**r
        for size in range(1, 5):
            for h in product([p**i for i in range(r+1)], repeat=size):
                if h[0] != max(h):
                    continue
                tested, zeros = carries(m, h)
                cases += 1
                count += tested
                killed += zeros
    for p in (2, 3, 5, 7, 11, 13):
        for r in range(1, 13):
            d = p**r
            gap = Fraction(p-1, p+1)*(d-Fraction(1, d))
            for k in range(r+1):
                a = d // p**k
                assert k*a*Fraction(p-1, p) <= Fraction(d, 4) <= gap
    print("rings", cases, "basis terms", count, "killed", killed)


def product4(a, b):
    """In F4 encode a0 + a1 u by a0 + 2 a1, with u squared equal to u+1."""
    a1, a0 = divmod(a, 2)
    b1, b0 = divmod(b, 2)
    return (a0*b0+a1*b1) % 2 + 2*((a0*b1+a1*b0+a1*b1) % 2)


def indicator():
    # The three increments lie in the lines of orders two in F4.
    # Total zero means equal binary coefficients on all three lines.
    # Interpolate the indicator, then return to the original coordinates.
    scalars = [1, 2, 3]
    inverse = [1, 3, 2]
    for x, y, z in product((0, 1), repeat=3):
        total = x ^ (2*y) ^ (3*z)
        assert ((1+x+y+z+x*y+x*z+y*z) % 2) == int(total == 0)
    assert all(product4(a, b) == 1 for a, b in zip(scalars, inverse))
    # In the truncated ring v_i^2=0, multiply the top form q by T=sum v_i.
    c01, c02, c12 = [product4(inverse[i], inverse[j])
                     for i, j in ((0, 1), (0, 2), (1, 2))]
    assert c01 ^ c02 ^ c12 == 0
    # Now q = T*(c01 v1 + c02 v2). Setting T=0 first loses everything.
    assert c01 and c02 and (c01 ^ c02) == c12
    print("F4 indicator verified on all 8 tuples")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    power_checks()
    indicator()
