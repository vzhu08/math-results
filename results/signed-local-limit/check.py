"""Exact prefix and tail constants for the standardized central masses."""
from fractions import Fraction


def variance(n):
    return n*(n+1)*(2*n+1)//6


def check():
    # The coefficient of x^j counts subsets of {1,...,n} of sum j.
    coeff = [1]
    last = None
    falls = []
    gains = []
    for n in range(1, 225):
        coeff.extend([0]*n)
        for j in range(len(coeff)-1, n-1, -1):
            coeff[j] += coeff[j-n]
        if n % 4 not in (0, 3):
            continue
        assert sum(coeff) == 2**n
        central = coeff[n*(n+1)//4]
        scaled = Fraction(variance(n)*central**2, 4**n)
        if n in (32, 64, 128, 224):
            higher = []
            for b in range(2, len(coeff), 2):
                atom = coeff[(len(coeff)-1+b)//2]
                change = (variance(n)+b**2)*atom**2-variance(n)*central**2
                assert change != 0
                if change > 0:
                    higher.append(b)
            assert higher == list(range(2, max(higher)+1, 2))
            print("n and largest improving even weight", n, max(higher))
        if last is not None:
            k, old = last
            if scaled <= old:
                falls.append((k, n, scaled-old))
            if k >= 16:
                assert scaled > old
                gains.append((scaled-old, k, n))
        last = n, scaled
    assert [(i, j) for i, j, _ in falls] == [(3, 4), (8, 11), (15, 16)]
    assert len(gains) == 104
    print("Non-increases", falls)
    print("Increases from 16", len(gains))
    print("Smallest increase in squared mass at", min(gains)[1:])
    assert 480*224**2*227*16*3**28 < 8**28
    print("Tail comparison verified at 224")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check()
