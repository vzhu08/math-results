"""Exact checks on split squares with axial and oblique faces. Python 3.8+."""
from fractions import Fraction as Q
from itertools import product


def check(n, oblique):
    """A = I + (1,1)(1,1)^T, u = 2x-y, -A grad u = (-3,0)."""
    size = n * n
    matrix = [[Q(0) for _ in range(size + 2)] for _ in range(size + 2)]
    directions = [(1, 0), (0, 1), (1, 1)]
    scale = Q(1, n)

    def point(i, j):
        return ((i + Q(1, 3)) / n, (j + Q(1, 4)) / n)

    def side(x, y):
        return x + y - 1 if oblique else x - Q(1, 2)

    def add(i, j, weight):
        if i is not None:
            matrix[i][i] += weight
        if j is not None:
            matrix[j][j] += weight
        if i is not None and j is not None:
            matrix[i][j] -= weight
            matrix[j][i] -= weight

    # h = 2 is within a factor two of the largest cell diameter for both splits.
    for i, j in product(range(n), repeat=2):
        add(i * n + j, size + int(side(*point(i, j)) > 0), scale**2 / 2)

    flux = Q(0)
    through = 0
    # Intersect every full step with the open square. Retain short chords.
    for i, j in product(range(-1, n), repeat=2):
        x, y = point(i, j)
        for a, b in directions:
            lo, hi = Q(0), Q(1)
            for z, v in [(x, a), (y, b)]:
                if v:
                    lo, hi = max(lo, -z * n), min(hi, (1 - z) * n)
                elif not 0 < z < 1:
                    hi = Q(-1)
            if lo >= hi:
                continue
            p = (x + lo * a / n, y + lo * b / n)
            q = (x + hi * a / n, y + hi * b / n)
            left = i * n + j if lo == 0 else None
            right = (i + a) * n + j + b if hi == 1 else None
            conductance = 1 / (hi - lo)
            add(left, right, conductance)
            if side(*p) < 0 < side(*q):
                flux += conductance * (2 * (p[0] - q[0]) - (p[1] - q[1]))
                through += int(left is None and right is None)

    # Successive elimination of the auxiliary vertices.
    for k in range(size):
        if matrix[k][k] <= 0:
            raise ArithmeticError("nonpositive pivot")
        neighbors = [j for j in range(k + 1, size + 2) if matrix[k][j]]
        for i in neighbors:
            ratio = matrix[i][k] / matrix[k][k]
            for j in neighbors:
                matrix[i][j] -= ratio * matrix[k][j]
    a, b = matrix[size][size:]
    c, d = matrix[size + 1][size:]
    if not (b == c < 0 and a + b > 0 and c + d > 0 and flux == -3):
        raise ArithmeticError((a, b, c, d, flux))
    print(n, "oblique" if oblique else "axial", "flux", flux,
          "boundary-only crossings", through, "Schur check passed")
    return through


if __name__ == "__main__":
    total = sum(check(n, oblique) for n in (4, 6, 8) for oblique in (False, True))
    if not total:
        raise ArithmeticError("short chord case not exercised")
