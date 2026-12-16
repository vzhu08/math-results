"""Exact tests of first exits, three-step asymptotics, and the modified flow.

Python 3.8+ standard library, assertions required.
"""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


def trial(a, t, b, n):
    """First n iterates including the exit, exact values through that index."""
    x = [Q(a), Q(b)]
    for i in range(1, n):
        assert x[i] > 0
        x.append(t + i / x[i] - x[i - 1] - x[i])
    assert x[n] < 0
    return x


def examples():
    for a, t, starts, exits in (
        (3, 7, (Q(1, 4), Q(1, 2), 3, 5), (3, 8, 11, 2)),
        (1, 150, (Q(1, 2), Q(3, 2), Q(297, 2), 150), (3, 6, 5, 2)),
    ):
        assert list(starts) == sorted(set(starts))
        assert [i % 2 for i in exits] == [1, 0, 1, 0]
        for b, i in zip(starts, exits):
            x = trial(a, t, b, i)
            assert min(x[:-1]) > Q(1, 1000)
            if t == 150:
                print(i, *(str(r) for r in x[1:]))
        print("A =", a, "K =", -t, "first exits", exits)


# The following test uses closed intervals whose endpoints are integers
# in units of 1/D. Round outward on division. The inputs are dyadic.
D = 1 << 2048


def enclosure(a, t, b, exit_index):
    """Check first exit with b an interval in the units above."""
    lo = hi = a * D
    left, right = b
    for n in range(1, exit_index):
        assert 0 < left <= right
        lower = t * D + n * D**2 // right - right - hi
        upper = t * D - ((-n * D**2) // left) - left - lo
        lo, hi = left, right
        left, right = lower, upper
    assert left <= right < 0


def families(a, m):
    # Take even m so the sufficient threshold is rational.
    assert a in (1, 2, 4, 8) and m > 0 and not m % 2
    h = 5 * a + Q(m + 1, a)
    t = 128 * (m + 1) ** 2 * 36 * (m + 1) * h * 3 ** (3 * m // 2)
    assert t.denominator == 1
    t = int(t)
    prev_lo, prev_hi = 0, (t + 1) * D
    for j in range(m + 1):
        c = (2 * j + 1) * D // (2 * a)
        r = (t - a) * D - c
        # Enclose the positive root b of b - 1/b = r/D.
        b0 = (r + isqrt(r**2 + 4 * D**2)) // 2
        assert prev_lo < c < t * D // 2 < b0 < b0 + 1 < prev_hi
        enclosure(a, t, (c, c), 3 * j + 3)
        enclosure(a, t, (b0, b0 + 1), 3 * j + 5)
        prev_lo, prev_hi = c, b0
    enclosure(a, t, ((t + 1) * D, (t + 1) * D), 2)
    return 2 * m + 3


def flow():
    """Check the prefix flux and both defect laws on arbitrary data."""
    count = 0
    for n in range(2, 7):
        for start in (-3, 0):
            for entries in product((1, 2, 4), repeat=n + 1):
                x = (start,) + entries
                v = [start * (x[2] - x[1] - Q(1, x[1]))]
                v += [x[i] * (x[i - 1] - x[i + 1]) for i in range(1, n + 1)]
                diff = sum(x[i] * v[i] for i in range(1, n + 1))
                diff += sum(v[i] * x[i + 1] + v[i + 1] * x[i] for i in range(1, n))
                left = x[0] * x[1] * (x[1] + x[2])
                right = x[n] * x[n + 1] * (x[n - 1] + x[n])
                assert diff == left - right
                for k in (-7, 0):
                    s = [sum(x[i - 1 : i + 2]) + k for i in range(n + 1)]
                    f = [0] + [x[i] * s[i] - i for i in range(1, n + 1)]
                    for i in range(1, n):
                        df = v[i] * s[i] + x[i] * (sum(v[i - 1 : i + 2]) + 2)
                        assert df == x[i] * (f[i - 1] - f[i + 1]) + (
                            start * f[1] if i == 1 else 0
                        )
                    count += 1
    print(count, "prefix and defect tests")


def finite_arrays():
    """Check the one-round identities and equality case of the nested sums."""
    from math import comb
    from random import Random

    def energy(x):
        return sum(Q(a * a, 2) + a * b for a, b in zip(x, x[1:]))

    def defects(x, k):
        return [0] + [x[i] * (sum(x[i - 1 : i + 2]) + k) - i for i in range(1, len(x) - 1)]

    r = Random(5001)
    tested = 0
    for length in range(2, 13):
        for _ in range(20):
            k, h = Q(-r.randint(1, 30), 10), Q(1, 1 << 16)
            x = [0] + [Q(r.randint(1, 60), 7) for _ in range(length)] + [0]
            v = [0] + [x[i] * (x[i - 1] - x[i + 1]) for i in range(1, length + 1)] + [0]
            y = [a + h * b for a, b in zip(x, v)]
            assert sum(y) == sum(x)
            assert energy(y) - energy(x) == h * h * energy(v)
            f, g = defects(x, k), defects(y, k + 2 * h)
            for i in range(1, length):
                lin = h * x[i] * (f[i - 1] - f[i + 1])
                quad = h * h * v[i] * (sum(v[i - 1 : i + 2]) + 2)
                assert g[i] == f[i] + lin + quad
                tested += 1
    print(tested, "array residuals")
    count = 0
    for c in (Q(1, 3), Q(7, 4), Q(0)):
        g = [Q(13)] * 26
        for p in range(1, 26):
            g = [Q(1, 7) + c * sum(g[:j]) for j in range(26)]
            for j in range(26):
                interior = Q(1, 7) * sum(comb(j, s) * c**s for s in range(p))
                assert g[j] == interior + 13 * comb(j, p) * c**p
                count += 1
    print(count, "nested sum identities")

if __name__ == "__main__":
    examples()
    count = sum(families(a, m) for a in (1, 2, 4, 8) for m in (2, 6, 12, 24))
    print(count, "enclosed exits")
    flow()
    finite_arrays()
