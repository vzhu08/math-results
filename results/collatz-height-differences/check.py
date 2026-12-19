"""Exact checks for Collatz height differences. Python 3.7+.

The delay record is an external input. Checking its witness here does not
establish maximality. The small first-arrival residue census is independent.
"""

from fractions import Fraction

D = 28019077177231758495
M = 2**20


def counts(n):
    """Ordinary steps and odd departures. Cut off rather than assume termination."""
    h = o = 0
    while n > 1:
        if h >= 3000:
            raise ArithmeticError("first arrival not found")
        if n % 2:
            o += 1
            n = 3 * n + 1
        else:
            n //= 2
        h += 1
    return h, o


def census():
    # Process odd cores in increasing order. Each new core need only be
    # followed to its first smaller odd core, whose counts were checked.
    table = [(0, 0)]
    for n in range(3, M, 2):
        x = n
        e = o = 0
        while x >= n:
            if e + o >= 3000:
                raise ArithmeticError("small core failed to descend")
            x = 3 * x + 1
            a = (x & -x).bit_length() - 1
            e += a
            o += 1
            x >>= a
        u, v = table[x // 2]
        e += u
        o += v
        assert (1 << e) * 993 * 3**32 <= (1 << 61) * n * 3**o
        table.append((e, o))
    assert table[993 // 2] == (61, 32)
    return len(table)


def main():
    assert counts(D)[0] == 2456 and counts(993) == (93, 32)
    print("delay witness", D, counts(D))
    print("odd cores below", M, census())
    t = Fraction(61, 1000)
    assert (Fraction(9, 50) + Fraction(2456, M)) / 3 < t
    upper = Fraction(2**61, 3**32 * 993) * (1 + t + t*t / (2 * (1 - t/3)))
    c = Fraction(1331964, 1000000)
    assert upper < c and c * Fraction(974, 973) < Fraction(4, 3)
    assert c**25 < 6**4
    print("rational upper bound", upper)
    exceptional = []
    for n in range(1, 973):
        a, b = counts(n)
        h, o = counts(n+1)
        v, j = h - a, o - b
        r = Fraction(2)**v / Fraction(6)**j
        if not Fraction(3, 4) < r < Fraction(4, 3):
            exceptional.append((n, v, j))
    print("exceptions", exceptional)
    assert [(n, v) for n, v, _ in exceptional] == [
        (1, 1), (2, 6), (4, 3), (5, 3), (8, 16)]


if __name__ == "__main__":
    main()
