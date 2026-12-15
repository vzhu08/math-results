"""Finite checks for Kimberling 13(1). Run with Python 3.9+ and assertions."""


def least(mask):
    return (mask & -mask).bit_length() - 1


def moves(n):
    # Bit i of backwards records a visit to limit-i.
    limit = 2 * n
    pos, backwards = 3, 3 << (limit - 1)
    up = down = x = 1
    for i in range(1, n):
        available = (~down & ~(backwards >> (limit - x))) & ((1 << x) - 1)
        if available:
            d = -least(available)
            down |= 1 << -d
        else:
            d = least(~(up | (pos >> x)))
            up |= 1 << d
        y = x + d
        assert 0 < y <= 2 * i and not (pos >> y & 1)
        pos |= 1 << y
        backwards |= 1 << (limit - y)
        yield x, d, least(~pos)
        x = y


def check(n):
    seen, used = {1}, {0}
    r = f = total = 0
    peak_start = None
    first = [1]
    cases = 0
    for i, (x, d, s) in enumerate(moves(n), 2):
        y = x + d
        if i <= 1000:
            legal = (j for j in range(x - 1, 0, -1)
                     if j not in seen and j - x not in used)
            landing = next(legal, None)
            if landing is None:
                landing = next(j for j in range(x + 1, 2 * i)
                               if j not in seen and j - x not in used)
            assert y == landing
        assert y not in seen and d not in used and 0 < y <= 2 * i - 2
        seen.add(y)
        used.add(d)
        if i <= 16:
            first.append(y)
        if d > 0:
            r += 1
            total += d
            peak_start = x
        else:
            f += 1
            if peak_start is not None:
                assert 8 * x <= 24 * f + 18 * s + 3 * peak_start
            peak_start = None
        assert r <= f + s - 1
        assert 292 * (total + 3 * s * r) >= 195 * r * r
        e = max(f - r, 0)
        if i <= 1000:
            for k in range(f + 1):
                lhs = 1274 * (total + s * r + (2 + 3 * s) * k)
                lhs += 2535 * k * k + 294 * s * (4 * k + s)
                rhs = 637 * ((r + k) * (r + k + 1) + e * (e + 1))
                assert lhs >= rhs
                cases += 1
        if i in (1000, 10000, n):
            print(i, y, s, r, total, f"{total / (r*r):.8f}")
    assert first == [1, 2, 4, 3, 6, 10, 8, 5, 11, 7, 12, 19, 14, 22, 16, 9]
    print("Cutoff tests:", cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    check(100000)
