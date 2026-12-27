"""Rational certificate for stratified logarithmic-integral ratio deviations.

One arbitrary point per closed decimal decade. Every displayed interval is
rounded out to 0.001 ppm. No floating-point arithmetic enters the bounds.
"""

from fractions import Fraction as Q
from math import isqrt

A = Q("1.320323631693739147855624220029111556865246720569466826638896846")
SHIFT = Q(".3863")
TWIN = Q(".75739")
BILLION = 10**9


class Box:
    """Closed rational interval with outward enclosure arithmetic."""

    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(hi) if hi is not None else self.lo
        assert self.lo <= self.hi

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __mul__(self, other):
        products = [p * q for p in (self.lo, self.hi) for q in (other.lo, other.hi)]
        return Box(min(products), max(products))

    def inv(self):
        assert self.lo > 0
        return Box(1 / self.hi, 1 / self.lo)


def log_box(u):
    """Use 24 terms of twice atanh, then enclose in decimal rationals."""
    assert 1 <= u <= 2
    t = (u - 1) / (u + 1)
    lo = 2 * sum(t**j / j for j in range(1, 48, 2))
    hi = lo + 2 * t**49 / (49 * (1 - t*t))
    scale = 10**21
    return Box(Q(lo * scale // 1, scale), Q(-(-hi * scale // 1), scale))


K = log_box(Q(2))
LOG10 = Box(3) * K + log_box(Q(5, 4))
assert K.hi < Q(".7") and 4 * LOG10.lo > 9
assert 4 * LOG10.lo + SHIFT > 23 * Q(".4")
assert Q(101, 100) * 8 * Q(1, 23)**7 / (1 - Q(1, 23))**2 < Q(4, BILLION)
assert Q(101, 100) * K.hi * (1 + SHIFT / 9)**2 < Q(".8")


def scaled_integral(k):
    # M_j = integral from 1 to 2 of (log(t) - SHIFT)^j dt.
    c, moment = [Box(1)], Box(1)
    endpoint = Box(1)
    for j in range(1, 7):
        endpoint = endpoint * (K + Box(-SHIFT))
        moment = Box(2) * endpoint + Box(-(-SHIFT)**j) + Box(-j) * moment
        c.append(Box((-1)**j * (1 if k == 1 else j + 1)) * moment)
    return c


def convolution(f, g):
    h = [Box(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] = h[i+j] + a*b
    return h


def polynomial(k, node, beta):
    factor = Box(1) if k == 1 else Box(A) * beta
    assert 0 < factor.lo <= factor.hi <= Q(101, 100)
    f = [factor * a for a in scaled_integral(k)]
    for _ in range(k):
        f = convolution(f, node)
    f[0] = f[0] + Box(-1)
    return f


def bounds(f, k, i, kind='single'):
    # 10^i <= x <= 10^(i+1), y = 1/(log(x)+SHIFT).
    y = (Box(i, i+1) * LOG10 + Box(SHIFT)).inv()
    val = Box(0)
    for c in reversed(f):
        val = val*y + c
    # Account for Taylor tails and the negative sponsor twin correction.
    count = 1 if kind == "single" else 2
    tail = Q(4*count, BILLION)
    val = val + Box(-tail, tail)
    if k == 2:
        eps = Q(".8") / 10**i
        val = val + (Box(-eps, eps) if kind == "difference" else Box(-count*eps, 0))
    return val.lo * BILLION // 1, -(-val.hi * BILLION // 1)


def deviation(pairs):
    # The sum of squared pairwise differences divided by N(N-1)
    # is the sample variance. Bound distances before squaring.
    n = len(pairs)
    lo = hi = 0
    for j, (a, b) in enumerate(pairs):
        for c, d in pairs[:j]:
            lo += max(0, a-d, c-b)**2
            hi += max(b-c, d-a)**2
    den = n*(n-1)
    return isqrt(lo // den), isqrt(hi // den) + 1


def paired_gain(f, g, k):
    # Enclose f+g and f-g first, retaining correlations in their polynomials.
    assert len(f) == len(g)
    plus = [a+b for a, b in zip(f, g)]
    minus = [a+(-b) for a, b in zip(f, g)]
    return [(bounds(plus, k, i, "sum"), bounds(minus, k, i, "difference"))
            for i in range(4, 151)]


def gain_lower(pairs):
    # Difference of variances in squared ppm, rounded down.
    n, total = len(pairs), 0
    for j, ((a, b), (c, d)) in enumerate(pairs):
        for (e, f), (g, h) in pairs[:j]:
            total += min(u*v for u in (a-f, b-e) for v in (c-h, d-g))
    return total // (n*(n-1)*10**6)


def certify():
    def shift(b):
        c = log_box(Q(b)) + Box(-SHIFT)
        assert -SHIFT < c.lo <= c.hi < 0
        return [Box(1), c]

    methods = [
        ("corrected", [Box(1), Box(0), Box("-.052")], Box(TWIN)),
        ("original", shift("1.469465"), Box("4.0156") * (LOG10 * LOG10).inv()),
        ("March21", shift("1.465416"), Box(TWIN)),
        ("Rev3.2", shift("1.470"), Box(TWIN)),
    ]
    for k in [1, 2]:
        intervals = []
        short = polynomial(k, [Box(1), Box(Q('.384')-SHIFT)], Box(TWIN))
        for name, node, beta in methods:
            f = polynomial(k, node, beta)
            r = [bounds(f, k, i) for i in range(4, 151)]
            pair = deviation(r), deviation(r[1:-1])
            print(name, k, "SD in ppb, all and strict", pair)
            intervals.append(pair)
            if name in ("original", "Rev3.2"):
                diff = paired_gain(f, short, k)
                gains = gain_lower(diff), gain_lower(diff[1:-1])
                print(name, k, "variance minus short, lower bounds in ppm^2", gains)
                assert min(gains) > 0
        for col in [0, 1]:
            assert intervals[0][col][1] < min(t[col][0] for t in intervals[1:])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    certify()
