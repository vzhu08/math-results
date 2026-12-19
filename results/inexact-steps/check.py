"""Exact examples for the fixed-schedule relative error obstruction."""
from fractions import Fraction as F
from itertools import product


def sign(x):
    return 1 if x >= 0 else -1


def caps(e):
    # Squared caps are rational even when the caps themselves are not.
    level = F(1)
    weights = []
    while level*e*e < 4:
        weights.append(level*e*e/16)
        level += weights[-1]
    return weights


def replay(e, weights, steps):
    m = len(weights)
    T = 2**m-1
    t = F(0)
    windows = []
    for h in steps:
        if abs(h) >= T:
            windows.append(t)
        t += abs(h)
    slots = [[] for _ in range(m)]
    for end in windows:
        a = end-T
        for j in range(m):
            b = a+2**(m-j-1)
            slots[j].append((a, b))
            a = b
        assert a == end
    # Positions and gradients divided by their respective caps.
    v = [sum((max(0, min(b, 0)-a) for a, b in row), F(0)) for row in slots]
    assert sum(w*z for w, z in zip(weights, v)) <= T
    u, t = 1+len(steps)*T, F(0)
    for h in steps:
        q = abs(h)
        if not q:
            continue
        long = q >= T
        err = e*e/16+int(long)
        norm = F(1)
        covered = F(0)
        for j, row in enumerate(slots):
            for a, b in row:
                if b <= t <= b+2**(m-j-1)-1:
                    assert abs(v[j]) >= 1
            overlap = sum(max(0, min(t+q, b)-max(t, a)) for a, b in row)
            covered += overlap
            w = overlap/q
            g = max(-1, min(v[j], 1))
            r = v[j]-h*(1-w)*g
            d = (1-w)*g-sign(h)*w*sign(r)
            err += weights[j]*(d-g)**2
            norm += weights[j]*g*g
            v[j] -= h*d
            assert abs(v[j]) == abs(r)+overlap
        assert covered <= q and err <= e*e*norm
        if long:
            assert e*e*norm >= 4
        else:
            u -= h
        assert u >= 1
        t += q


def planar(steps):
    u, v = len(steps)+1, F(1)
    for h in steps:
        s = sign(v)
        if h < 1:
            a, b = 1, 0
        else:
            a = 1/h
            b = s*(1-sign(abs(v)-h)/h)
        assert (a-1)**2+(b-s)**2 <= 1
        u, v = u-h*a, v-h*b
        assert u >= 1 and abs(v) >= 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for e in (F(1, 2), F(3, 4), F(9, 10)):
        weights = caps(e)
        T = F(2**len(weights)-1)
        for a, b in product((0, T/5, T-1, T, 3*T), repeat=2):
            replay(e, weights, [a, -b, T, T/3, -17*T/15, -T, T-1, 1, 2*T])
        replay(e, weights, [F(2**j) for j in reversed(range(len(weights)))]+[T])
        print("26 geometric tests at", e, "with", len(weights), "auxiliary axes")
    for steps in product(map(F, [-3, 0, F(1, 2), 1, 2, 5]), repeat=4):
        planar(steps)
    print("1296 planar schedules passed")
