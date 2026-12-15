"""Check constants and count inversions on the walk. Python 3.9+."""
from fractions import Fraction as F

from rises import moves


def constants():
    e, c, g, k, h = map(F, ('.31', '.29', '.1664', '.01', '.2'))
    p = F(2, 3)
    P, b = p*p, 2*e-4*e*e
    assert P+c*c-g > 0 and g > c*c and P+g+e*e < 1
    assert b == F('.2356')
    # 2(sqrt(A+e^2)-sqrt(A)) > b/2 by squaring twice.
    t = b/4
    assert e*e > t*t and (e*e-t*t)**2 > 4*t*t*(P+g)
    assert F('.7815')**2 < P+g and F('.6017')**2 < P+c*c-g
    assert 2*(F('.7815')+F('.6017')-2*p) >= F('.0997')
    assert F('.0997')+b/2+b-2*c == F('-.1269')
    assert F('.1')**2 == k and F('.42')**2 == k+g
    assert 2*F('.42') < 5*h and 2*h*F('.1') == h*h
    assert 2*h*(F('.42')-F('.1')) == F('.128')
    assert (2*p+2*c-1)/(P+2*c*c+k) == F(41100, 28019) > F(22, 15)


def inversions(n):
    tree = [0]*(2*n+4)
    starts = []
    count = 0
    for x, d, _ in moves(n):
        if d < 0:
            continue
        larger = len(starts)
        j = x
        while j:
            larger -= tree[j]
            j -= j & -j
        if len(starts) < 1000:
            assert larger == sum(w > x for w in starts)
        count += larger
        starts.append(x)
        j = x
        while j < len(tree):
            tree[j] += 1
            j += j & -j
        if len(starts) in (1000, 10000, 50000):
            print(len(starts), count)
        if len(starts) == 50000:
            return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    constants()
    assert inversions(100000) == 177485361
