"""Finite endpoint and local divisor checks for FILTER.md (Python 3.8+)."""
from math import isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def term(p, j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, p*b - a
    return a


def candidates(s):
    return [j for j in range(19, s+2, 4)
            if prime(j) and s*(s*s-1) % j == 0]


if __name__ == "__main__":
    assert (term(3, 5), term(3, 6)) == (55, 12**2)
    assert (term(338, 3), term(338, 4)) == (114243, 6214**2)
    assert term(6, 7) == 40391 == 239*13**2 < term(3, 19)
    assert term(34, 4) < 40391 < term(35, 4)
    bad = []
    for s in range(2, 384):
        if prime(s):
            js = candidates(s)
            if len(js) != len({j % 32 for j in js}):
                bad.append((s, js))
    assert bad == [(383, [191, 383])]
    assert 23 in candidates(47)
    for p in range(6, 104, 4):
        for j in range(3, 500, 2):
            assert (term(p, j) - j) % 32 == 0
    print("First repeated index residue:", bad[0])
