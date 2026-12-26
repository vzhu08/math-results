"""Finite checks for unbounded growth in LIFE with three-step memory."""
from collections import Counter

S = {(2, -2), (2, -1), (3, -3), (3, 0), (4, -3), (4, -1), (5, -3),
     (5, -1), (8, -3), (8, -2), (8, 3), (8, 4), (9, -3), (9, -2),
     (9, 2), (9, 5), (10, 1), (10, 2), (11, 3)}


def life(a):
    counts = Counter((x+i, y+j) for x, y in a
                     for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j)
    return {v for v, n in counts.items() if n == 3 or (n == 2 and v in a)}


def orbit(a, n):
    states = [a]
    for _ in range(n):
        states.append(life(states[-1]))
    return states


def shift(a, d):
    return {(x+d, y+d) for x, y in a}


def distance(a, b):
    return min(max(abs(x-i), abs(y-j)) for x, y in a for i, j in b)


def check(condition):
    if not condition:
        raise ArithmeticError("certificate mismatch")


def xspan(a):
    x = [i for i, _ in a]
    return min(x), max(x)


ROWS = (
    "0010010010",
    "0010001110",
    "0010101111",
    "1000110010",
    "0010000110",
    "1011011100",
    "0110000100",
    "0010000101",
    "1010111110",
    "0001100010",
    "1000000011",
    "0101110110",
    "1110111010",
    "0100100110",
    "0110001111",
    "1101000001",
    "1101001100",
    "1111000101",
    "0010100101",
)


def short():
    a = {(x-1, y+1) for y, row in enumerate(ROWS)
         for x, bit in enumerate(row) if bit == "1"}
    b, c = life(a), life(life(a))
    check((len(a), len(b), len(c)) == (87, 47, 44))
    check(life((a & b) | (a & c) | (b & c)) == c)
    d = {(5, 9), (5, 10), (5, 11)}
    e = {(4, 10), (5, 10), (6, 10)}
    check(life(d) == e and life(e) == d)

    def left(h):
        return {(x-4, y) for x, y in h}

    f = orbit(c, 8)
    check([len(h) for h in f[:8]] == [44, 41, 46, 44, 45, 40, 46, 40])
    check(f[8] == (left(c) | d))
    for i, h in enumerate(f[:8]):
        check(xspan(h)[1] <= 7)
        k = (d, e)[i % 2]
        check(life(left(h) | k) == left(f[i+1]) | life(k))
        check(life(left(k) | k) == left(life(k)) | life(k))
    print("Short cycle and all overlap checks verified")
    print("Head populations:", [len(h) for h in f[:8]])


def small_seed():
    a, b, c = orbit(S, 2)
    check(life((a & b) | (a & c) | (b & c)) == c)
    check((len(a), len(b), len(c)) == (19, 21, 22))
    y = orbit(c, 698)[-1]
    h = {v for v in y if v[0] < 9}
    r = {v for v in y if 9 <= v[0] < 60}
    g = y - h - r
    check((len(h), len(r), len(g)) == (90, 26, 5))
    f, p, q = orbit(h, 288), orbit(r, 2), orbit(g, 4)
    u, v, w = (set.union(*z[:-1]) for z in (f, p, q))
    check(p[2] == r and q[4] == shift(g, 1))
    d = f[288] - shift(h, -24)
    check(f[288] == (shift(h, -24) | d))
    check(len(d) == 32 and life(d) == d)
    check(xspan(u) == (-66, 6) and xspan(d) == (-23, 6))
    check(xspan(v) == (11, 41) and xspan(w) == (100, 103))
    check(distance(d, shift(u, -24)) == distance(d, shift(d, -24)) == 7)
    print("Startup and translated returns verified")
    print("Horizontal ranges of H sweep, D, R sweep and G sweep:")
    print(xspan(u), xspan(d), xspan(v), xspan(w))


if __name__ == "__main__":
    short()
    small_seed()
