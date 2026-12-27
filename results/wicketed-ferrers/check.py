"""Exhaustive independent input generators and both round trips, size 8 to 16."""

from collections import Counter
from functools import lru_cache
from itertools import accumulate, product

from bijection import forward, inverse


@lru_cache(None)
def words(length):
    return tuple(map("".join, product("EN", repeat=length)))


@lru_cache(None)
def rows(path):
    return tuple(i - j for j, i in enumerate(i for i, c in enumerate(path) if c == "N"))


def legal(p, h, a, b):
    outer, inner = rows(p), rows(h)
    return (a >= 1 and b >= 1 and b + len(inner) < len(outer)
            and all(a + w < outer[b+j-1] for j, w in enumerate(inner)))


def inputs(n):
    for size in range(2, (n-4)//2 + 1):
        for e in words(n-size-2):
            p = "E" + e + "N"
            for f in words(size-2):
                h = "E" + f + "N"
                for a in range(1, rows(p)[-1] - rows(h)[-1]):
                    for b in range(1, len(rows(p)) - len(rows(h))):
                        if legal(p, h, a, b):
                            yield p, h, a, b


def products(n):
    extra = n - 8
    for k in range(extra//2 + 1):
        for d in words(2*k):
            if d.count("E") != k:
                continue
            if min([0] + list(accumulate(1 if c == "E" else -1 for c in d))) < 0:
                continue
            m = extra - 2*k
            for v in words(m):
                for i in range(m+1):
                    for j in range(i, m+1):
                        for l in range(j, m+1):
                            yield v[:i], v[i:j], v[j:l], v[l:], d


def input_stats(p, h, a, b):
    assert all(s[0] == "E" and s[-1] == "N" for s in (p, h))
    assert legal(p, h, a, b)
    r = max(d for d in range(b) if legal(p, h, a+d, b-d))
    return len(p) + len(h), len(h), r


def output_stats(x, y, z, w, d):
    word = w
    while "EN" in word:
        word = word.replace("EN", "")
    dyck = d
    while "EN" in dyck:
        dyck = dyck.replace("EN", "")
    assert not dyck
    return (8 + len(x+y+z+w+d), 2 + (len(w)-len(word)+len(d))//2, z.count("NE"))


def check(n):
    src, dst = Counter(), Counter()
    for obj in inputs(n):
        code = forward(*obj)
        assert inverse(*code) == obj
        stats = input_stats(*obj)
        assert stats == output_stats(*code)
        src[stats] += 1
    for code in products(n):
        obj = inverse(*code)
        assert forward(*obj) == code
        stats = output_stats(*code)
        assert stats == input_stats(*obj)
        dst[stats] += 1
    assert src == dst
    print(n, sum(src.values()), len(src), max(r for _, _, r in src))
    return sum(src.values())


if __name__ == "__main__":
    assert __debug__, "run without -O"
    print("size, count, joint bins, largest shift")
    counts = [check(n) for n in range(8, 17)]
    assert counts == [1, 8, 41, 168, 602, 1968, 6021, 17512, 48950]
