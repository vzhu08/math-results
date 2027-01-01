"""Exact coefficient certificate for the four-step ADMM inequality (Python 3)."""
from fractions import Fraction as F


def base(a, v, point):
    """Scalar quadratic Q after minimizing over z0, in (x1,z1,...,x4,z4)."""
    b = a * v
    h = b / (1 + v)
    s = (a + 1) * v / (4 + 3 * v)
    x = [0, *point[::2]]
    z = [(1 + s) * (x[4] - x[1]), *point[1::2]]
    r = [x[i] + z[i] for i in range(5)]
    d = [0] + [z[i] - z[i-1] for i in range(1, 5)]
    y = [0]
    for i in range(1, 5):
        y.append(y[-1] - r[i])

    def edge(i, j, X, D, c, flow, weight):
        u = X[j] - X[i]
        loss = 2 * (y[i] - y[j]) * X[j] + 2 * D[i] * u + c * u**2
        mono = (y[j] + D[j] - y[i] - D[i]) * u - c * u**2
        return flow * loss - 2 * weight * mono

    q = z[0]**2 - 4 * (4 + h) * r[4]**2 - (8 + 2*h) * d[4]**2
    q += sum(a*x[i]**2 + b*z[i]**2 + r[i]**2 for i in range(1, 5))
    q += edge(1, 4, x, d, a, 1, s)
    for k in range(1, 4):
        q += edge(k, k+1, x, d, a, k-1, (k-1)*(k+h))
        q += edge(k, k+1, z, [0]*5, b, k, k*(k+h))
    return (1+v) * (4+3*v)**2 * q


def add(x, y):
    return [a+b for a, b in zip(x, y)]


def sample(i, j):
    # Verify the null direction of the full form. Restrict to x1+z1=0.
    def q(x):
        return base(F(1+i), F(j), x)
    shift = [j, 1] * 4
    units = [[int(l == k) for l in range(8)] for k in range(8)]
    assert q(shift) == 0
    assert all(q(add(u, shift)) == q(u) for u in units)
    basis = [[1, -1] + [0]*6] + units[2:]
    vals = [q(u) for u in basis]
    return [(q(add(u, w)) - vals[k] - vals[l])/2
            for k, u in enumerate(basis) for l, w in enumerate(basis)]


def coefficients(values):
    """Newton forward interpolation at consecutive nonnegative integers."""
    result = [[F(0)] * len(values[0]) for _ in values]
    basis = [F(1)]
    for k in range(len(values)):
        for row, c in zip(result, basis):
            for j, value in enumerate(values[0]):
                row[j] += c * value
        values = [[x-y for x, y in zip(b, a)] for a, b in zip(values, values[1:])]
        basis = [(x-k*y)/(k+1) for x, y in zip([F(0)]+basis, basis+[F(0)])]
    return result


def pivots(flat):
    m = [flat[k:k+7] for k in range(0, 49, 7)]
    assert all(a.denominator == 1 for a in flat)
    rank = 0
    minors = []
    det = F(1)
    for i in range(7):
        p = m[i][i]
        assert p >= 0
        if not p:
            assert not any(m[i][i:])
            continue
        det *= p
        minors.append(int(det))
        rank += 1
        for j in range(i+1, 7):
            for k in range(i+1, 7):
                m[j][k] -= m[j][i] * m[i][k] / p
    return rank, minors


if __name__ == "__main__":
    # Bidegrees of the cleared matrix and its product with shift
    # are at most (2,4) and (2,5), respectively.
    samples = [coefficients([sample(i, j) for j in range(6)]) for i in range(3)]
    for j, column in enumerate(zip(*samples)):
        for i, matrix in enumerate(coefficients(column)):
            rank, minors = pivots(matrix)
            if j == 5:
                assert rank == 0
            else:
                print(i, j, rank, minors)
