"""Dyadic enclosure of equioscillating interpolation grids. Python 3.7+."""
from functools import reduce
from math import cos, factorial, pi
from operator import mul


def prod(xs):
    return reduce(mul, xs)


def comb(n, k):
    return factorial(n) // (factorial(k) * factorial(n-k))


S = 1 << 256
R = 1 << 160  # radius R/S = 2^-96


class I:
    """Interval [lo/S, hi/S]. Division and products round outwards."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        if self.lo > self.hi:
            raise ArithmeticError("empty interval")

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, b):
        if type(b) == int:
            return I(self.lo+b*S, self.hi+b*S)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if type(b) == int:
            if b < 0:
                return (-self) * (-b)
            return I(self.lo*b, self.hi*b)
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ArithmeticError("division by possible zero")
        return I(S*S//self.hi, -((-S*S)//self.lo))

    def mid(self):
        return (self.lo+self.hi)//2

    def bound(self):
        return max(-self.lo, self.hi)


def dot(u, v):
    v = list(v)
    if len(u) != len(v):
        raise ArithmeticError("dot product dimension")
    return sum(a*b for a, b in zip(u, v))


def grid(z):
    n = len(z)
    m = (n-1)//2
    left = [I(-S)] + z[:m]
    x = left + ([I(0)] if n % 2 == 0 else []) + [-t for t in left[::-1]]
    y = z[m:-1] + ([I(0)] if n % 2 else [])
    if any(t.hi >= u.lo for t, u in zip(x, x[1:])):
        raise ArithmeticError("unordered nodes")
    if any(not (x[i].hi < t.lo and t.hi < x[i+1].lo) for i, t in enumerate(y)):
        raise ArithmeticError("peak outside gap")
    return x, y


def weights(x):
    return [prod(t-u for k, u in enumerate(x) if k != j).reciprocal()
            for j, t in enumerate(x)]


def evaluate(z):
    """Equations and Jacobian in the node, peak, height coordinates."""
    n = len(z)
    x, y = grid(z)
    m = (n-1)//2
    w = weights(x)
    # Differentiation at nodes. Diagonal handled by subtracting the value.
    D = [[w[k] * (w[j]*(t-u)).reciprocal() if j != k else I(0)
          for k, u in enumerate(x)] for j, t in enumerate(x)]
    f, J = [], []
    for i, t in enumerate(y):
        s = [(-1)**(i-j if j <= i else j-i-1) for j in range(n+1)]
        v = [dot(row, (a-s[j] for a in s)) for j, row in enumerate(D)]
        d = [t-a for a in x]
        p = prod(d)
        r = [a.reciprocal() for a in d]
        total, square = sum(r), dot(r, r)
        L = [p*a*b for a, b in zip(w, r)]
        L1 = [a*(total-b) for a, b in zip(L, r)]
        L2 = [a*(total-b) - c*(square-b*b) for a, b, c in zip(L1, r, L)]
        for order, basis, following in [(0, L, L1), (1, L1, L2)]:
            if order and i == n//2:  # odd degree, stationary by symmetry
                continue
            f.append(dot(s, basis) - (0 if order else z[-1]))
            row = [v[n-j]*basis[n-j]-v[j]*basis[j] for j in range(1, m+1)]
            row += [dot(s, following) if i == k else I(0) for k in range(n//2)]
            row += [I(0) if order else I(-S)]
            J.append(row)
    if len(f) != n or any(len(row) != n for row in J):
        raise ArithmeticError("invalid dimensions")
    return f, J


def inverse(J):
    """Approximate inverse by fixed-point elimination. Checked afterwards."""
    n = len(J)
    A = [[a.mid() for a in row] + [S*int(i == k) for k in range(n)]
         for i, row in enumerate(J)]
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(A[i][j]))
        A[j], A[k] = A[k], A[j]
        pivot = A[j][j]
        A[j] = [a*S//pivot for a in A[j]]
        for i in range(n):
            if i != j:
                f = A[i][j]
                A[i] = [a-f*b//S for a, b in zip(A[i], A[j])]
    return [[I(a) for a in row[n:]] for row in A]


def center(n):
    """Untrusted starting approximation. Only the final inequalities count."""
    c = [cos((i+0.35)*pi/(n+0.7)) for i in range(n+1)]
    a = [round(-S*t/c[0]) for t in c]
    b = [(a[i]+a[i+1])//2 for i in range(n//2)]
    z = a[1:1+(n-1)//2]+b+[2*S]
    for _ in range(15):
        f, J = evaluate([I(t) for t in z])
        B = inverse(J)
        step = [dot(row, f).mid() for row in B]
        if max(map(abs, step)) < R//(1 << 64):
            break
        z = [t-h for t, h in zip(z, step)]
    return z


def certify(n):
    z = center(n)
    f, J = evaluate([I(t) for t in z])
    B = inverse(J)
    box = [I(t-R, t+R) for t in z]
    _, Jbox = evaluate(box)
    residual = max(dot(row, f).bound() for row in B)
    contraction = max(sum((int(i == j)-dot(row, col)).bound()
                          for j, col in enumerate(zip(*Jbox)))
                      for i, row in enumerate(B))
    if residual*1024 >= R or contraction*1024 >= S:
        raise ArithmeticError("contraction test failed")
    return box, residual, contraction


def absdiff(x, j, k):
    if j == k:
        return I(0)
    return x[max(j, k)] - x[min(j, k)]


def bernstein(x, w, i):
    # Homogeneous coefficients in u=1-s and v=s for the affine gap parameter s.
    A, B = [I(S)], []
    for j, weight in enumerate(w):
        a, b = absdiff(x, i, j), absdiff(x, i+1, j)
        if weight.lo <= 0 <= weight.hi:
            raise ArithmeticError("uncertain weight sign")
        c = weight if weight.lo > 0 else -weight

        def step(P):
            return [a*l+b*r for l, r in zip(P+[I(0)], [I(0)]+P)]
        B = [t+c*h for t, h in zip(step(B), A)]
        A = step(A)
    n = len(x)-1
    return [t * I(comb(n, k)*S).reciprocal() for k,t in enumerate(B)]


def scaled_value(q, r):
    # 10^(6d) times the Bernstein polynomial at r/10^6, d=len(q)-1.
    d = len(q)-1
    return sum(a*comb(d, k)*r**k*(10**6-r)**(d-k) for k, a in enumerate(q))


def check_shape(n, box):
    x, _ = grid(box)
    w = weights(x)
    upper = []
    for i in range((n+1)//2):
        c = bernstein(x, w, i)
        q = [(c[k+2]-2*c[k+1]+c[k])*n*(n-1) for k in range(n-1)]
        if n == 38 and i == 0:
            if not (1991*S < 10**6*q[-1].lo and 10**6*q[-1].hi < 1992*S):
                raise ArithmeticError("exceptional coefficient")
            if scaled_value(q, 999869).hi >= 0 or scaled_value(q, 999870).lo <= 0:
                raise ArithmeticError("inflection bracket")
            q.pop()
        upper.append(max(a.hi for a in q))
    if n < 38 and 1000*max(upper) >= -13*S:
        raise ArithmeticError("lower degree sign")
    if n == 38 and 5*max(upper) >= -2*S:
        raise ArithmeticError("remaining coefficients")
    return max(upper)


if __name__ == "__main__":
    for n in range(2, 39):
        box, residual, contraction = certify(n)
        bound = check_shape(n, box)
        # These decimals are only for display. All decisions use integers.
        print(n, "res/r %.3g  norm %.3g  other coeffs %.9f" %
              (residual/R, contraction/S, bound/S))
    print("PASS: degrees 2 through 38, including both inflection brackets by reflection.")
