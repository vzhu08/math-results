"""Exact finite checks for the inflections of a star with one edge subdivided.

Vincent Zhu directed the research. OpenAI Codex developed these checks.
Run with Python 3.7 or later. All coefficients are in ascending order.
"""

from fractions import Fraction
from math import factorial


def comb(n, k):
    return factorial(n) // (factorial(k) * factorial(n - k))


def connected_counts(parents):
    """Each vertex after 0 has one parent of smaller index."""
    n = len(parents) + 1
    # Each connected set has a unique vertex closest to the root.
    # At that vertex, take an optional rooted set from each child.
    rooted = [[0, 1] for _ in range(n)]
    counts = [0] * (n + 1)
    for v in reversed(range(n)):
        for k, count in enumerate(rooted[v]):
            counts[k] += count
        if v:
            u = parents[v - 1]
            branch = [1] + rooted[v][1:]
            product = [0] * (len(rooted[u]) + len(branch) - 1)
            for i, a in enumerate(rooted[u]):
                for j, b in enumerate(branch):
                    product[i + j] += a * b
            rooted[u] = product
    return counts


def curvature(m):
    # Vertices 1,...,m+1 attach to the center. The last extends the branch.
    counts = connected_counts([0] * (m + 1) + [m + 1])
    n = m + 3
    # Expand R(1-q) as a sum of (1-q)^k q^(n-k), then differentiate twice.
    coeffs = [0] * (n + 1)
    for k, count in enumerate(counts):
        for j in range(k + 1):
            coeffs[n - k + j] += count * comb(k, j) * (-1) ** j
    actual = [i * (i - 1) * coeffs[i] for i in range(2, n + 1)]
    expected = [4, -6] + [0] * m
    expected[m - 1] += m * (m + 1)
    expected[m] += m * (m + 1) * (m + 2)
    expected[m + 1] -= (m + 1) * (m + 2) * (m + 3)
    if actual != expected:
        raise ArithmeticError(f"Curvature formula failed for m={m}")
    return actual


def variations(coeffs, a, b):
    """Sign variations of [16(1+x)]^n D((a+bx)/(16(1+x)))."""
    h = [coeffs[-1]]
    for i, c in enumerate(reversed(coeffs[:-1]), 1):
        h = [a * u + b * v + c * 16**i * comb(i, j)
             for j, (u, v) in enumerate(zip(h + [0], [0] + h))]
    signs = [x > 0 for x in h if x]
    return sum(u != v for u, v in zip(signs, signs[1:]))


def evaluate(poly, q):
    return sum(c * q**i for i, c in enumerate(poly))


def check():
    for m in range(1, 30):
        poly = curvature(m)
        mid = evaluate(poly, Fraction(11, 16))
        bounds = variations(poly, 0, 11), variations(poly, 11, 16)
        if not (evaluate(poly, 0) > 0 > evaluate(poly, 1)
                and (mid < 0 if m <= 3 else mid > 0)
                and bounds == ((1, 0) if m <= 3 else (0, 1))):
            raise ArithmeticError(f"Split table failed for m={m}")
    print("m=1..29: split table and endpoint signs verified")

    poly = curvature(30)
    points = [Fraction(1, 20), Fraction(1, 10), Fraction(3, 10), Fraction(1, 3)]
    a, b, c, d = [evaluate(poly, 1 - p) for p in points]
    if not (a < -79 and b > 55 and c < Fraction(-1, 100) and d > Fraction(1, 25)
            and variations(poly, 0, 16) == 3):
        raise ArithmeticError("Witness failed")
    print("m=30: four strict bounds verified, three roots in (0,1)")


if __name__ == "__main__":
    check()
