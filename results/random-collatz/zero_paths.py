"""Count rational zero paths and check the stopping bound for Prize 0."""
from array import array
from fractions import Fraction
from itertools import product


def odd(x):
    return x // (x & -x) if x else 0


def counts(levels):
    # Upper bounds include every intermediate numerator needed at that level.
    hi = [0]*(levels+1)
    hi[levels] = 3**levels-1
    for i in reversed(range(levels)):
        hi[i] = (hi[i+1]+3**i)//2
    prev = array("H", [0])*(hi[0]+1)
    prev[0] = 1
    for m in range(1, levels+1):
        b = 3**(m-1)
        row = array("H", [0])*(hi[m]+1)
        best = (2**m+1, 0)
        for a in range(1, hi[m]+1, 2):
            if a % 3:
                row[a] = prev[odd(a+b)] + prev[odd(abs(a-b))]
                if a < 3*b and row[a] < best[0]:
                    best = (row[a], a)
        yield m, best, row
        prev = row


def check_paths(m, row):
    # Verify the coupling directly, including early valuation mismatches.
    b = 3**m
    for a in range(1, b, 2):
        if not a % 3:
            continue
        success = 0
        for signs in product([-1, 1], repeat=m):
            c = a
            for j, sign in enumerate(signs):
                c = odd(c+sign*3**(m-1-j))
            if c:
                continue
            success += 1
            for d in (2, 5, 23, 64):
                x = (a*pow(b, 2**(d-1)-1, 2**d)) % (2**d)
                v = abs(b*x-a)
                k = 1
                for sign in signs:
                    x = 3*x+sign
                    k *= x & -x
                    x = odd(x)
                assert k >= (v & -v)
        assert success == row[a]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p = Fraction(69, 512)
    for m, (z, a), row in counts(13):
        print(f"m={m}, minimum {z}/{2**m} at a={a}")
        assert z >= p*2**m
        if m <= 6:
            check_paths(m, row)
    assert 3**200 < 2**317
    assert Fraction(317, 300)*((1-p)*65 + 26*p) < 64*Fraction(99, 100)
