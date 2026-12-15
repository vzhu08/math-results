"""Independent corner enclosure from shifts alone. Python 3.12, python-flint 0.8."""
from math import comb

from flint import arb, arb_mat, ctx


def product(*polys):
    v = [1]
    for p in polys:
        u = [arb(0)] * (len(v)+len(p)-1)
        for i, x in enumerate(v):
            for j, y in enumerate(p):
                u[i+j] += x*y
        v = u
    return v


def companion(p):
    n = len(p)-1
    return arb_mat([[int(i+1 == j) for j in range(n)] for i in range(n-1)]
                   + [[-c for c in p[:0:-1]]])


def identity(n):
    return arb_mat([[int(i == j) for j in range(n)] for i in range(n)])


def dot_matrix(p, q):
    # For two sequences satisfying the recurrences p,q the sum of pointwise
    # products is the bilinear form on initial values with this matrix.
    T = companion(q)
    I = identity(T.nrows())
    D = p[-1]*I
    for c in reversed(p[:-1]):
        D = D*T+c*I
    row = arb_mat([D.inv().tolist()[0]])
    rows = []
    for _ in p[1:]:
        rows.append(row)
        row = row*T
    return arb_mat([sum((p[j-i]*rows[j] for j in range(i, len(rows))),
                        arb_mat(1, T.nrows())).tolist()[0] for i in range(len(rows))])


def run(odd):
    one = arb(1)
    if odd:
        t, a, d = arb(2).sqrt()-1, (arb(5).sqrt()-3)/2, 1
    else:
        t, a, d = one/2, (arb(105).sqrt()-11)/4, -1
    # Characteristic factors in descending order. Include a zero root for w.
    slow = [[1, -1]]*4
    wall = [[1, -a]]*3
    poles = [1, d*t, -d*t*t]
    tilted = [1, d*t*a, -d*t*t*a*a]
    pi = product([1, 0], *wall, *([poles]*4), *([tilted]*3))
    pj = product([1, 0], *wall, poles)
    pp = product([1, 0], *wall, *slow)
    m, n, h = len(pi)-1, len(pj)-1, len(pp)-1
    assert (m, n, h) == (18, 6, 8)

    # Coefficients of r(tz) for the two truncated directions.
    weights = [arb(0)]
    for k in range(1, m+n+10):
        weights.append((t**k if k == (1 if odd else 2) else 0)
                       -d*t*weights[k-1]+(d*t*t*weights[k-2] if k > 1 else 0))

    def image(X, Y, k, l):
        # L applied to binom(i,k) binom(j,l) X^i Y^j.
        # Taylor-expand r(tX(1+s)) to sum the untruncated direction.
        z = t*X
        num = [z, z] if odd else [z*z, 2*z*z, z*z]
        D = [1+d*z-d*z*z, d*z-2*d*z*z, -d*z*z]
        r = []
        for b in range(k+1):
            r.append(((num+[0]*4)[b]-sum(D[c]*r[b-c]
                      for c in range(1, min(2, b)+1)))/D[0])

        def base(i, j):
            return X**i * Y**j * comb(i, k)*comb(j, l)

        def error(i, j):
            first = X**i * Y**j * comb(j, l)*sum(
                r[b]*comb(i, k-b) for b in range(k+1))
            return (base(i, j) - first
                    - sum(weights[b]*base(i-b, j+b) for b in range(1, i+1))
                    - sum(weights[b]*base(i, j-b) for b in range(1, j+1)))
        return ([[base(i, j) for j in range(h)] for i in range(h)],
                [[error(i, j) for j in range(n+4)] for i in range(m+4)])

    # The last column is the prescribed homogeneous cubic i*j*(i+j),
    # up to a term of degree two, absorbed by the first six columns.
    basis = [image(X, Y, k, l) for X, Y in [(one, one), (a, one), (one, a)]
             for k in range(3) for l in range(3-k)]
    basis.extend([image(one, one, 2, 1), image(one, one, 1, 2)])
    fields, errors = zip(*basis)

    def combine(values):
        return values[:-2] + [2*(values[-2]+values[-1])]

    def constraints(E):
        return ([sum(c*E[i+m-b][j] for b, c in enumerate(pi))
                 for i in range(4) for j in range(n+4)]
                + [sum(c*E[i][j+n-b] for b, c in enumerate(pj))
                   for i in range(m+4) for j in range(4)])
    rows = [combine(list(col)) for col in zip(*map(constraints, errors))]
    # Select independent constraints. The inverse is certified in ball arithmetic.
    idx = [0, 1, 3, 12, 20, 30, 31, 32, 40, 41, 43, 44, 47, 48, 51, 52, 59, 71]
    A = arb_mat([rows[i][:18] for i in idx])
    assert abs(A.det()) > 0
    rhs = arb_mat([[-rows[i][18]] for i in idx])
    coeff = [b[0] for b in A.solve(rhs).tolist()] + [one]

    def assemble(data, r, s):
        return arb_mat([[sum(b*v for b, v in zip(coeff, combine([f[i][j] for f in data])))
                         for j in range(s)] for i in range(r)])

    P, Z = assemble(fields, h, h), assemble(errors, m, n)
    if not odd:
        P[0, 0] -= one/2
        P[0, 1] -= one/2
        for j in range(n):
            Z[0, j] += (weights[j]+(weights[j-1] if j else 0)-int(j < 2))/2

    def pair(A, p, q, B):
        C = dot_matrix(p, pi)*B*dot_matrix(q, pj).transpose()
        return sum(x*y for x, y in zip(A.entries(), C.entries()))

    tail = (identity(m)-companion(pi)).solve(Z)
    vals = [P[0, 0], pair(P.transpose(), pp, pp, Z), pair(tail, pi, pj, tail)]
    print("H" if odd else "G")
    lo = [2900, 146, 9] if odd else [7700, 9100, 147]
    hi = [3000, 147, 10] if odd else [7800, 9200, 148]
    for v, l, u in zip(vals, lo, hi):
        print(v.str(28))
        assert l < 1000*v < u


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ctx.prec = 512
    run(False)
    run(True)
