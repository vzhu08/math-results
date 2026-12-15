"""Exhaustive short-window checks for DEPTH.md, standard Python only."""

from collections import Counter
from math import factorial


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def endpoints(x, m, k=0, s=0, a=0):
    if not m:
        if x > 1:
            center = 1 if x % 4 == 1 else -1
            yield v2(x - center), k, s, (1 << k) * center - a
        return
    for sign in (-1, 1):
        y = 3 * x + sign
        n = v2(y)
        yield from endpoints(y >> n, m - 1, k + n, s + min(n, 2),
                             3 * a + (sign << k))


def check(x, m, peak):
    grouped = {}
    counts = Counter()
    top = 0
    for d, k, s, a in endpoints(x, m):
        assert v2(3 ** m * x - a) == k + d
        assert abs(a) * (2 ** m) <= (2 ** k) * (3 ** m)
        grouped.setdefault(k + d, set()).add(d)
        if d >= 2 * m + 2:
            counts[k + d - s] += 1
            top = max(top, counts[k + d - s])
    values = sorted(grouped)
    for v, w in zip(values, values[1:]):
        d = min(max(grouped[v]), max(grouped[w]))
        assert (2 ** (w - v + 1)) * (3 ** m) >= 2 ** (d + m)
    # Here D - m log_2(3/2) - 1 > m, covering the whole baseline range.
    assert top <= peak
    return top


if __name__ == "__main__":
    total = 0
    for m in range(1, 12):
        peak = factorial(m) // factorial(m // 2) // factorial(m - m // 2)
        for x in list(range(3, 122, 2)) + [2 ** 44 + 3, 3 ** 34 - 2]:
            check(x, m, peak)
            total += 2 ** m
        assert check(1 + (1 << (4 * m + 3)), m, peak) == peak
        total += 2 ** m
    print("Checked", total, "sign words including absorbed paths.")
