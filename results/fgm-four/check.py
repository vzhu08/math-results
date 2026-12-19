"""Outward-rounded integer interval proof for four FGM updates."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions required")

S = 10**30


class I:
    def __init__(self, lo, hi=None):
        self.l = lo*S if hi is None else lo
        self.h = lo*S if hi is None else hi
        assert self.l <= self.h

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, other):
        b = box(other)
        return I(self.l+b.l, self.h+b.h)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = box(other)
        p = [x*y for x in (self.l, self.h) for y in (b.l, b.h)]
        return I(min(p)//S, -((-max(p))//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = box(other)
        assert b.l*b.h > 0
        return self*I(S*S//b.h, -((-S*S)//b.l))

    def root(self):
        return I(isqrt(self.l*S), isqrt(self.h*S)+1)

    def __repr__(self):
        return str((self.l/S, self.h/S))


def box(x):
    return x if isinstance(x, I) else I(x)


def solve(rows):
    for k in range(len(rows)):
        r = rows[k]
        pivot = r[k]
        rows[k] = [x/pivot for x in r]
        for j, u in enumerate(rows):
            if j != k:
                rows[j] = [x-u[k]*y for x, y in zip(u, rows[k])]
    return [row[-1] for row in rows]


def certificate(a, b, c):
    C = 4+a+b+a*b
    r = c*(1+b+a*b)
    assert 0 < r.l and r.h < S
    v = [I(1)]*4+[-r, C]
    E = [[I(int(i == j)) for j in range(6)] for i in range(6)]
    g = E[:5]+[[I(0)]*6]
    x = y = E[5]
    z = []
    for i, beta in enumerate((0, a, b, c, 0)):
        u = [t-h for t, h in zip(x, g[i])]
        z.append(u)
        x = [t+beta*(t-h) for t, h in zip(u, y)]
        y = u
    z.append(g[5])
    data = {1:817, 2:236, 3:46, 10:419, 12:1785, 13:113, 20:132,
            21:353, 23:3506, 30:61, 31:95, 32:147, 34:10486, 35:202,
            40:140, 41:312, 42:807, 43:6296, 45:3305, 50:347,
            51:740, 52:1016, 53:1030, 54:374}
    forms, cols = {}, {}
    for e in data:
        i, j = divmod(e, 10)
        d = [p-q for p, q in zip(z[i], z[j])]
        A = [[g[j][s]*d[t]+g[j][t]*d[s] for t in range(6)] for s in range(5)]
        forms[e] = A
        cols[e] = [I(int(j == k)-int(i == k)) for k in range(5)]
        cols[e] += [sum(p*q for p, q in zip(row, v)) for row in A]
    rhs = [I(0)]*9+[-2*r]
    pivots = [1, 2, 3, 34, 35, 40, 41, 42, 52, 53]
    weights = {e:I(value)/10000 for e, value in data.items() if e not in pivots}
    mat = [[cols[e][k] for e in pivots]+
           [rhs[k]-sum(w*cols[e][k] for e, w in weights.items())] for k in range(10)]
    weights.update(zip(pivots, solve(mat)))
    print('min weight', min(w.l for w in weights.values())/S)
    assert all(w.l > 0 for w in weights.values())
    M = [[sum(weights[e]*A[i][j] for e, A in forms.items())-2*int(i == j == 4)
          for j in range(5)] for i in range(5)]
    for i in range(5):
        print('pivot', M[i][i])
        assert M[i][i].l*1000 > S*[69, 251, 398, 123, 33][i]
        for j in range(i+1, 5):
            for k in range(i+1, 5):
                M[j][k] -= M[j][i]*M[i][k]/M[i][i]
    value = (r/C)*(r/C)
    assert value.l*10**15 > 29184501651824*S
    assert value.h*10**15 < 29184501651826*S
    print('value', value)


t = I(1)
params = []
for _ in range(4):
    u = (1+(1+4*t*t).root())/2
    params.append((t-1)/u)
    t = u
print(params)
certificate(*params[1:])
