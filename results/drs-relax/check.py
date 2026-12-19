"""Exact certificates for relaxed Douglas--Rachford. Python 3 and SymPy 1.14."""
import sympy as s

l, J, x, y = s.symbols("l J x y")
R = s.Rational
H = R(183, 100)
k = J/(J+2*l)
r = 2*J*l/(J+l)
D = 1-l*l/(J+l)
K = s.Matrix([[k-(1-l)**2, k-D, D],
              [k-D, k-1+r/H, 1-r/H],
              [D, 1-r/H, -1+r/H+J*(1+2/l)/H]])


def positive(expr, lo, hi, start=0):
    """Check signs separately, allowing a zero at lambda=0 only."""
    for part in s.fraction(s.factor(expr)):
        poly = s.Poly(part.subs(J, start+y), l, y)
        d = poly.degree(l)
        transformed = sum(c*(lo+hi*x)**i*(1+x)**(d-i)*y**j
                          for (i, j), c in poly.terms())
        assert min(s.Poly(transformed, x, y).coeffs()) > 0
        assert poly.eval({l: hi, y: 0}) > 0
        if lo:
            assert poly.eval({l: lo, y: 0}) > 0
        else:
            assert poly.eval(y, 0).as_expr() != 0


def check_minors(matrix, lo, hi, start=0, endpoint=False):
    for i in range(1, matrix.rows+1):
        det = s.factor(matrix[:i, :i].det(method="domain-ge"))
        if endpoint and i >= 4:
            det = s.cancel(det/(1+l-l*l))
        positive(det, lo, hi, start)


def terminal(n, values, lo, hi, endpoint=False):
    # Linear forms in w, a1, b1, ..., an, bn, c.
    E = s.eye(2*n+2).columnspace()
    w = E[0]
    f = [(0*w, 0*w)]
    g = f.copy()
    for i in range(1, n+1):
        a, b = E[2*i-1:2*i+1]
        u = w-a
        v = u-a-b
        f.append((u, a))
        g.append((v, b))
        w = w-l*(a+b)
    f.append((v, E[-1]))
    T = 1+(n-1)*l
    h = s.Matrix([2*T]+[0, 1]*n+[0])
    base = E[0]*E[0].T/(2*T)
    forms, columns, free = [], [], []
    for arr in (f, g):
        for i, (u, a) in enumerate(arr):
            for j, (v, b) in enumerate(arr):
                if i == j or (arr is g and j == 0):
                    continue
                if i >= 2:
                    free.append(len(forms))
                M = b*(u-v).T
                if arr is f:
                    M += (a-b)*(a-b).T/(2*H)
                M = M+M.T
                forms.append(M)
                flow = [int(t == j and arr is group)-int(t == i and arr is group)
                        for group in (f, g) for t in range(1, len(group))]
                columns.append(flow+list(M*h))
    A = s.Matrix(columns).T.applyfunc(s.expand)
    rhs = s.Matrix([0]*n+[1]+[0]*(n-1)+[1]+list(-base*h))
    rows = [i for i in range(A.rows) if i not in (2*n+1, 4*n+1)]
    cols = [i for i in range(A.cols) if i not in free]
    weights = s.zeros(len(forms), 1)
    assert len(values) == len(free)
    for i, val in zip(free, values):
        weights[i] = s.factor(val)
    square = A.extract(rows, cols)
    det = s.factor(square.det(method="domain-ge"))
    positive(s.sign(det.subs(l, lo))*det, lo, hi)
    sol = square.inv(method="DM")*(rhs-A*weights).extract(rows, [0])
    for i, val in zip(cols, sol):
        weights[i] = s.factor(val)
    assert (A*weights-rhs).applyfunc(s.factor).is_zero_matrix
    for val in weights:
        if val != 0:
            positive(val, lo, hi)
    M = base+sum((c*B for c, B in zip(weights, forms)), s.zeros(len(h)))
    check_minors(M[1:, 1:].applyfunc(s.factor), lo, hi, endpoint=endpoint)
    print("Terminal", n, lo, hi, "passed")


def affine(n, lo, hi, left, right):
    values = [(a+(b-a)*(l-lo)/(hi-lo))/1000 for a, b in zip(left, right)]
    terminal(n, values, lo, hi)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for start, lo, hi in [(R(413, 100)-2*l, 0, R(1, 3)),
                          (2+4*l, R(1, 3), R(1, 2)),
                          (2+2*l, R(1, 2), R(25, 16)),
                          (5, R(25, 16), R(81, 50))]:
        check_minors(K, lo, hi, start)
        print("Propagation", lo, hi, "passed")
    affine(2, R(1, 2), R(15, 16),
           [214,337,715,74,70,119,285], [119,247,851,87,96,188,247])
    affine(3, R(1, 3), R(1, 2),
           [105,237,220,43,141,133,234,730,65,40,59,119,190,332,117,222],
           [98,231,255,59,97,131,225,799,64,52,73,163,195,345,110,200])
    terminal(2, [0, (47*l-53)/(50*(2*l+1)), 29*(l+1)/(25*(2*l+1)),
                 0, R(3, 50), R(1, 10), 0], R(25, 16), R(81, 50), True)
