"""Exact arithmetic spot checks for both theorems. No convergence test."""
from fractions import Fraction as F


def pair():
    # A box containing the indicated ball suffices for the cone condition.
    r = F(1, 4)
    assert (1 - r) * (F(1, 2) - r) - r * r == F(1, 8)
    assert F(1, 2) + r < 1
    for n in (1, 2, 3, 8, 10, 101, 10**6):
        x, y, z = n * n, n + 1, F(1)
        offset = F(2, n) + F(1, n * n)
        assert x * (z + offset) == y * y
        excess = 2 * n * y - x - n * n
        assert excess == 2 * n
        assert F(excess * excess, 4 * n * n + 1) >= F(4, 5)


def stage(R, Q, M):
    # R is the truncation radius, Q is the norm of the target q.
    assert R >= 4 and Q >= 64 * R**2 and M >= 1 + R + 2 * Q
    delta = F(1, R)
    alpha = delta / (64 * M)
    eta = alpha / 128
    assert F(1, 2) <= 1 - alpha <= 1 + alpha <= 2
    assert alpha / 8 - 3 * eta == 13 * eta
    assert 3 * eta + 2 * M * alpha <= delta / 16 < (delta - eta) / 4
    assert 2 * eta * (13 * eta) - 4 * eta**2 == 22 * eta**2
    length = F(9, 8)
    assert Q / F(8) - length * R - F(1, 16) - length**2 > 0
    assert 1 - F(1, 8) - F(1, 16) - F(1, 8) == F(11, 16)
    for T in (1, R // 2, R):
        bound = length * (T + 1 + R) / (Q - length)
        assert 0 < bound < 2 * delta


if __name__ == "__main__":
    pair()
    for radius in (4, 5, 16, 1000, 10**6):
        for norm in (64 * radius**2, 100 * radius**3):
            for extra in (0, 1, 10**20):
                stage(radius, norm, 1 + radius + 2 * norm + extra)
    print("Passed the ball, residual, separation and stage checks.")
