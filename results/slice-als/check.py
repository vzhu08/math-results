"""Exact trajectory checks. Run with Python 3 and SymPy, assertions enabled."""
from random import Random

from sympy import Matrix, diag, eye, zeros


def paired(y, z):
    """Flatten outer products of corresponding columns, z index first."""
    return Matrix(z.rows * y.rows, y.cols,
                  lambda i, j: z[i // y.rows, j] * y[i % y.rows, j])


def trajectory(slices, start, frame=None, initial_y=None):
    n, r = start.shape
    m = 2 * r - 1
    k = 3 * r + m
    x, y, z = [zeros(n, k) for _ in range(3)]
    x[:, :2*r] = start.row_join(start)
    if frame is None:
        frame = eye(n)[:, :2]
    if initial_y is not None:
        y[:, :2*r] = initial_y
    for i in range(3*r):
        z[:, i] = frame[:, int(i >= r)]
    group = [list(range(j*r, (j+1)*r)) for j in range(3)]
    a, b, c = group
    selectors = [eye(3*r)[j*r:(j+1)*r, :] for j in range(3)]
    p, q = 1, 2
    steps = 0
    target = Matrix.hstack(*slices)
    initial = (target - x*paired(y, z).T).norm() ** 2
    errors = [initial]

    def fit(mode, indices, tie):
        nonlocal steps
        if mode is z:
            data = Matrix.vstack(*(s.reshape(1, n*n) for s in slices))
            design = paired(y, x)
        elif mode is x:
            data = target
            design = paired(y, z)
        else:
            data = Matrix.hstack(*(s.T for s in slices))
            design = paired(x, z)
        # Full residual minus all frozen columns.
        frozen = [i for i in range(k) if i not in indices]
        rhs = data.T - design[:, frozen] * mode[:, frozen].T
        d = design[:, indices]
        # Demand zero secondary cost AND check all primary normal equations.
        # A unique solution here is necessarily the prescribed minimizer.
        lhs = (d.T * d).col_join(tie)
        vec = (d.T * rhs).col_join(zeros(tie.rows, n))
        sol, free = lhs.gauss_jordan_solve(vec)
        assert free.rows == 0 and lhs * sol == vec
        for j, idx in enumerate(indices):
            mode[:, idx] = sol[j, :].T
        assert design.T * (data.T - design*mode.T) == zeros(k, n)
        loss = (target - x*paired(y, z).T).norm() ** 2
        assert loss <= errors[-1]
        errors.append(loss)
        steps += 1

    def sweep(left, right):
        nonlocal p, q
        for j in range(m):
            fit(right, a+b+c, selectors[q] - selectors[p] - selectors[0])
            tie = selectors[p].row_join(zeros(r, 1))
            store = (-selectors[q][0, :]).row_join(eye(1))
            fit(left, a+b+c+[3*r+j], tie.col_join(store))
            p, q = q, p

    fit(y, a+b, zeros(0, 2*r))
    fit(x, a+b, zeros(0, 2*r))
    sweep(x, y)
    fit(y, a+b+c, selectors[q] - selectors[0])
    fit(x, a+b+c, selectors[p])
    p, q = q, p
    fit(y, a+b+c, selectors[q])
    sweep(y, x)
    features = paired(y[:, 3*r:], x[:, 3*r:])
    assert features.rank() == m
    fit(z, list(range(k)), eye(k)[:3*r, :])
    assert steps == 4*m + 6 and errors[-1] == 0
    third = Matrix.vstack(*(s.reshape(1, n*n) for s in slices))
    proj = frame * (frame.T * frame).inv() * frame.T
    plateau = ((eye(n) - proj) * third).norm()**2
    assert all(v == plateau for v in errors[2:-1])
    assert z[:, :3*r] == zeros(n, 3*r)
    return steps, features


def check(n, r, seed, scale):
    gen = Random(seed)
    start = Matrix(n, r, lambda i, j: gen.choice([-1, 1]) if i > j else int(i == j))
    a, b, c = [Matrix(n, r, lambda i, j: gen.randrange(-30, 31)) for _ in range(3)]
    if scale:
        # Large, nearly equal columns and opposite leading coefficients.
        for f in (a, b, c):
            f[:, 0] += scale * Matrix.ones(n, 1)
            f[:, 1] += (scale if f is not c else -scale) * Matrix.ones(n, 1)
    slices = [a * diag(*c[i, :]) * b.T for i in range(n)]
    # From here on no factors are supplied to the optimizer.
    steps, features = trajectory(slices, start)
    assert features.row_join(paired(b, a)).rank() == 2*r-1
    return steps


def fixed(n, r, seed):
    # Both standard slices vanish. The third factor has rank at most two.
    gen = Random(seed)
    size = 1 << (128*r*r - 1).bit_length()

    def draw(k):
        return Matrix(n, k, lambda i, j: gen.randint(1, size))

    a = eye(n)[:, :r]
    b = Matrix(n, r, lambda i, j: (1+i)**j)
    c = Matrix(n, r, lambda i, j: int(i == n-2) + int(i == n-1)*(1+j))
    slices = [a * diag(*c[i, :]) * b.T for i in range(n)]
    start, frame, initial_y = draw(r), draw(2), draw(2*r)
    assert frame[:, 0].dot(frame[:, 1]) != 0
    steps, features = trajectory(slices, start, frame, initial_y)
    assert features.row_join(paired(b, a)).rank() == 2*r-1
    return steps


if __name__ == "__main__":
    cases = [(2, 1, 0, 0), (2, 2, 3, 0), (4, 3, 4, 0), (6, 4, 7, 0),
             (5, 3, 13, 10**24), (8, 5, 19, 0)]
    for args in cases:
        print(args, check(*args), "verified block fits")
    for args in [(4, 1, 12), (4, 2, 13), (5, 3, 14), (5, 4, 15)]:
        print(args, fixed(*args), "verified fits in random directions")
