"""Finite checks for the shifted Lucas identities and residue formulas (Python 3.8+)."""
from math import gcd, isqrt


def square(x):
    return isqrt(x) ** 2 == x


def orbit(p, length):
    u = [0, 1]
    for _ in range(1, length):
        u.append(p * u[-1] - u[-2])
    return u


def check_terms(p, length):
    u = orbit(p, length)
    prev = orbit(p * p - 2, length // 2)
    for m in range(4, length + 1):
        k = m // 2
        a, b, c = u[k - 1:k + 2]
        assert b * b + c * c - p * b * c == 1
        assert (p + 2) * (c - b) ** 2 - (p - 2) * (c + b) ** 2 == 4
        if m % 2 == 0:
            for s in (1, -1):
                f, g = c + s * b, b - s * a
                assert f * g == u[m] + s and gcd(f, g) == 1
                assert not (square(f) and square(g))
        else:
            for s in (1, -1):
                i, j = (k + 1, k) if s == 1 else (k, k + 1)
                v = 2 * u[j + 1] - p * u[j]
                assert u[i] * v == u[m] + s
                if i % 2 == 0:
                    assert gcd(u[i], v) == p and u[i] == p * prev[i // 2]
                    assert not square(u[i] // p) if i > 2 else not square(v // p)
                else:
                    assert gcd(u[i], v) == 1
                    assert v == (2 * u[j // 2 + 1] - p * u[j // 2]) ** 2 - 2
        assert not square(u[m] + 1) and not square(u[m] - 1)
        assert square(u[m]) == ((p, m) in {(3, 6), (338, 4)})


def residues(n):
    return {a for a in range(1, n) if (a * a - 1) % n == (n * n - 1) % a == 0}


if __name__ == "__main__":
    for p in range(3, 503):
        check_terms(p, 103)
    for x in range(3, 202):
        assert residues(x * x - 1) == {1, x, x * x - 2}
        assert residues(x * x + 1) == {1, x * x}
        assert residues(x * x) == {1, x * x - 1} | ({55} if x == 12 else set())
    assert orbit(338, 4)[3:] == [114243, 6214**2]
    for a in (55, 377):
        assert gcd(a, 12) == 1 and a*a - 3*a*12**2 + 12**4 == 1
    print("50000 term checks, 597 direct residue sets, both exceptions checked")
