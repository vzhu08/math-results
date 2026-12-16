"""Exact inner test for Soifer's problem. Python 3.7+, standard library."""

from fractions import Fraction as Q
from itertools import combinations


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def sub(u, v):
    return u[0] - v[0], u[1] - v[1]


def edges(p):
    return zip(p, p[1:] + p[:1])


def twice(p):
    return abs(sum(det(x, y) for x, y in edges(p)))


def cut(p, val):
    """Clip a cyclic polygon by the affine inequality val >= 0."""
    out = []
    for x, y in edges(p):
        a, b = val(x), val(y)
        if a >= 0:
            out.append(x)
        if a * b < 0:
            out.append(tuple((a * v - b * u) / (a - b) for u, v in zip(x, y)))
    return out


def section(p, y):
    xs = [x for x, h in p if h == y]
    for (a, b), (c, d) in edges(p):
        if (b - y) * (d - y) < 0:
            xs.append(a + (c - a) * (y - b) / (d - b))
    return min(xs), max(xs)


def above_phi(s):
    return s > 1 and s * (s - 1) > 1


def phi_sign(a, b):
    """Exact sign test for a + b phi > 0 over the rationals."""
    if not b:
        return a > 0
    return above_phi(-a / b) == (b < 0)


def depth(p):
    """Interior rational depth with s*width(-s)>1, or None."""
    if not p or not twice(p):
        return
    levels = sorted(set([-y for _, y in p]))
    widths = []
    for s in levels:
        a, b = section(p, -s)
        widths.append(b - a)
    for i in range(len(levels) - 1):
        a, b = levels[i : i + 2]
        if not above_phi(b):
            continue
        m = (widths[i + 1] - widths[i]) / (b - a)
        c = widths[i] - a * m
        candidates = [b]
        if above_phi(a):
            candidates.append(a)
        if m < 0 and a < -c / (2 * m) < b:
            candidates.append(-c / (2 * m))
        yes = any(above_phi(s) and s * (m * s + c) > 1 for s in candidates)
        at_phi = not above_phi(a) and phi_sign(m - 1, m + c)
        if not (yes or at_phi):
            continue
        # All coefficients are rational. Move strictly inside.
        if yes:
            t = next(s for s in candidates if above_phi(s) and s * (m * s + c) > 1)
            neighbor = b if t == a else a
            r = (t + neighbor) / 2
            while not (above_phi(r) and r * (m * r + c) > 1):
                r = (t + r) / 2
            return r
        lo, hi = a, b
        while True:
            r = (lo + hi) / 2
            if above_phi(r):
                if r * (m * r + c) > 1:
                    return r
                hi = r
            else:
                lo = r


def normalize(p, u, offset):
    """Use direction u, with middle line det(u,X)=offset."""
    u = tuple(map(Q, u))
    offset = Q(offset)
    q = [(u[0] * x + u[1] * y, det(u, (x, y)) - offset) for x, y in p]
    if not min(y for _, y in q) < 0 < max(y for _, y in q):
        return
    left, right = section(q, Q(0))
    w = right - left
    h = twice(q) / (4 * w)
    f = [((x - left) / w, y / h) for x, y in q]
    if max(y for _, y in f) <= 1:
        return
    den = u[0] ** 2 + u[1] ** 2

    def restore(x, y):
        a, b = left + w * x, offset + h * y
        return ((u[0] * a - u[1] * b) / den, (u[1] * a + u[0] * b) / den)

    return f, restore


def solve_line(p, u, offset):
    """Positive-area convex rational polygon, cyclic vertices. Return five points or None."""
    data = normalize(p, u, offset)
    if not data:
        return
    f, restore = data
    l, r = section(f, Q(1))
    g = cut(cut(f, lambda z: z[0] - 1 - z[1] * r), lambda z: z[1] * (l - 1) - z[0])
    s = depth(g)
    if s is None:
        return
    assert above_phi(s) and s < 2
    low, high = section(g, -s)
    w = 1 / s
    x = (low + high - w) / 2
    left = max(l, (1 - x) / s)
    right = min(r, (s - w - x) / s)
    assert left < right
    z = (left + right) / 2
    # Only the two middle points need remain fixed.
    stretch = Q(2)
    while True:
        points = [
            restore(x, -s * stretch),
            restore(x + w, -s * stretch),
            restore(1, 0),
            restore(z, stretch),
            restore(0, 0),
        ]
        if all(inside(p, t) for t in points):
            break
        stretch = (1 + stretch) / 2
    certify(p, points)
    return points


def inside(p, t):
    signs = [det(sub(b, a), sub(t, a)) for a, b in edges(p)]
    return min(signs) >= 0 or max(signs) <= 0


def certify(p, points):
    """Directly check containment and all ten strict inequalities."""
    assert len(points) == 5
    for pt in points:
        assert inside(p, pt)
    for x, y, z in combinations(points, 3):
        assert 4 * abs(det(sub(y, x), sub(z, x))) > twice(p)
