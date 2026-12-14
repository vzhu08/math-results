"""Exact finite checks of row symmetries, counts and two upper-proof steps."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, isqrt


def term(n, a, b):
    x, y = 0, 1
    for _ in range(n):
        x, y = y, a*y - b*x
    return x


def explicit(n, a, b):
    return sum(comb(n-1-j, j) * a**(n-1-2*j) * (-b)**j
               for j in range((n-1)//2+1))


def eligible(a, b):
    return b and all(a*a != j*b for j in range(1, 5))


def check_examples():
    b = 10**12
    n = term(6, 1, -b)
    assert n == (1+b)*(1+3*b) and b**5 > 17**5*n**2
    a = 10**12
    b = (3*a*a + isqrt(5*a**4) + 1)//2
    n = 2*a*a
    c = 3**10 * 5**4
    assert eligible(a, b) and 0 < abs(term(5, a, b)) <= n
    assert b**2 > 17**2*n and (2*c*n)**2 < b**3


def theta(d):
    if d == 4:
        return Fraction(2, 3)
    if d == 5:
        return Fraction(1, 2)
    u = Fraction(2, d//2)
    return (2+u)/(d-1+u)


def check_powers():
    for d in range(5, 201):
        t = theta(d)
        assert t < theta(d-1) and t < Fraction(3, d)
        assert (2+Fraction(d % 2, d//2))/d <= t
        assert t*(d-2) > 1
        if d >= 6:
            u = Fraction(1, d-1+Fraction(2, d//2))
            assert t == 1-(d-3)*u and t == (2+Fraction(2,d//2))*u
            assert t*d >= 2 and 1-t*(d-4) <= Fraction(1,7)
            assert (t > Fraction(3,d+1)) == (d < 8)
            assert (t < Fraction(3,d+1)) == (d >= 9)


def check(n, y):
    cnt = Counter()
    rows = defaultdict(list)
    real = set()
    bound = y**(n-1)
    for a in range(1, 2*y+1):
        for b in range(-3*y*y, 3*y*y+1):
            if not eligible(a, b):
                continue
            z = term(n, a, b)
            assert z and z == explicit(n, a, b)
            if abs(z) > bound:
                continue
            cnt[abs(z)] += 1
            rows[a, z].append(b)
            if 4*b < a*a:
                assert z > 0
                real.add(z)
    reflected = 0
    for (a, z), bs in rows.items():
        if n == 5 or n == 6:
            assert len(bs) <= 2
            if len(bs) == 2:
                assert (sum(bs) == 3*a*a if n == 5 else 3*sum(bs) == 4*a*a)
                assert 4*max(bs) > a*a
                reflected += 1
    assert len(rows) >= len(cnt) >= len(real)
    return sum(cnt.values()), len(cnt), len(real), reflected


if __name__ == "__main__":
    check_examples()
    check_powers()
    print("n, input count, absolute values, real-root values, reflections")
    for index in range(5, 16):
        print(index, *check(index, 17))
