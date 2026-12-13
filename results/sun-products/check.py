"""Exact checks for adjacent-product sums. Run with Python 3.7+ and assertions."""
import argparse


def anchor(n):
    return (n ** 3 - n) // 6


def lower(n, j):
    v = max(j - n % 2, 2 * n + n % 2 - 3 * j)
    return anchor(n) + ((n - j) ** 2 + v) // 2


def upper(n, j):
    return 2 * anchor(n) + (n - j) * (n + j - 3) // 2


def predicted(n, j):
    lo, hi = lower(n, j), upper(n, j)
    holes = {0: (1, 2, 4, 5), 1: (1, 2, 5), 2: (2,), 3: (2,)}
    out = set(range(lo, hi + 1))
    if j == (n + 1) // 2:
        out.remove(lo + 1)
    for d in holes.get(n - j, ()):
        out.remove(hi - d)
    return out


def scores(n):
    # Bit s means a path of score s. The mask tracks labels 1,...,n.
    paths = {(0, 0): 1}
    for mask in range(1 << n):
        free = [i + 1 for i in range(n) if not mask & (1 << i)]
        for j in range(n + 1):
            bits = paths.pop((mask, j), 0)
            if bits:
                for k in free:
                    key = (mask | (1 << (k - 1)), k)
                    paths[key] = paths.get(key, 0) | (bits << (j * k))
                if not free:
                    yield j, {s for s in range(bits.bit_length()) if (bits >> s) & 1}


def seeds(limit):
    for n in range(5, limit + 1):
        row = dict(scores(n))
        assert set(row) == set(range(1, n + 1))
        if n >= 9:
            for j, values in row.items():
                assert predicted(n, j) == values, (n, j)
        if n >= 6:
            assert set.union(*row.values()) == set(range(lower(n, n), upper(n, 1) + 1))
        assert [s for s in sorted(row[n]) if s & (s - 1) == 0] == [1 << anchor(n).bit_length()]
        assert any(s & (s - 1) == 0 for s in row[n - 2])
    print("Exact endpoint spectra checked for 9 through", limit)
    print("Free intervals from 6 and Sun's condition from 5 checked through", limit)


def cube_digits(a, places):
    # Newton iteration on the reciprocal cube root, with a few guard bits.
    # Correctness only needs the final pair of integer cube comparisons.
    p, x = 16, 0
    for i in reversed(range(p)):
        if a * (x + (1 << i)) ** 3 <= 1 << (3 * p):
            x += 1 << i
    while p < places + 10:
        q = min(2 * p - 8, places + 10)
        x = (x * ((4 << (3 * p)) - a * x ** 3) // 3) >> (4 * p - q)
        p = q
    z = (a * x * x) >> (2 * p - places)
    target = a << (3 * places)
    if (z + 1) ** 3 <= target:
        z += 1
    assert z ** 3 < target < (z + 1) ** 3
    return bin(z)[-places:]


def check_bits(max_k):
    for a in (3, 6, 12):
        bits = cube_digits(a, 2 * max_k)
        length = 1
        while "0" * length in bits or "1" * length in bits:
            length += 1
        for k in range(3, min(length, max_k + 1)):
            assert len(set(bits[k:2*k])) == 2, (a, k)
        print("radicand", a, "longest constant run", length - 1)
    print("No exceptional binary blocks for k = 3 through", max_k)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=12)
    parser.add_argument("--bits", type=int, default=1000000)
    opts = parser.parse_args()
    if not __debug__ or opts.limit < 11 or opts.bits < 3:
        parser.error("enable assertions and use limit >= 11 and bits >= 3")
    seeds(opts.limit)
    check_bits(opts.bits)
