"""Compare two expansions of signed Poisson moments over two feature types.

These finite checks validate the coefficient bookkeeping, not the tail limit.
Each key (a, b) denotes the coefficient of intensity_A**a * intensity_B**b.
"""

from collections import defaultdict
from fractions import Fraction
from math import factorial


def choose(n, k):
    if not 0 <= k <= n:
        return 0
    return factorial(n) // (factorial(k) * factorial(n - k))


def grow(previous, weights):
    """Add one unordered edge, labeling the new occurrences in a batch."""
    r = len(weights) - 1
    result = defaultdict(Fraction)
    for (a, b), coefficient in previous.items():
        for j in range(r + 1):
            # Introduce k fresh A and j-k fresh B. The factor 1/j!
            # for ordering this batch combines with the choice of types.
            for k in range(j + 1):
                old = sum(choose(a, i) * choose(b, r - j - i) * weights[i + k]
                          for i in range(r - j + 1))
                if old:
                    result[a + k, b + j - k] += (
                        coefficient * old * Fraction(choose(j, k), factorial(j)))
    return {key: value for key, value in result.items() if value}


def differences(values):
    result = []
    while values:
        result.append(values[0])
        values = [y - x for x, y in zip(values, values[1:])]
    return result


def direct(weights, m):
    """Newton expansion in the two counts, using Poisson factorial moments."""
    r = len(weights) - 1
    degree = r * m

    def statistic(a, b):
        return sum(choose(a, i) * choose(b, r - i) * value
                   for i, value in enumerate(weights))

    # Use actual integer counts on a rectangular grid. In particular, a
    # missing atom and every diagonal collision are handled by evaluation.
    rows = [differences([statistic(a, b)**m for b in range(degree + 1)])
            for a in range(degree + 1)]
    result = {}
    for b in range(degree + 1):
        for a, value in enumerate(differences([row[b] for row in rows])):
            if value:
                assert a + b <= degree
                result[a, b] = Fraction(value, factorial(a) * factorial(b))
    return result


def check():
    cases = slots = 0
    for r in range(1, 5):
        for weights in ([1] * (r + 1),
                        [(-1)**i for i in range(r + 1)],
                        [2*i - r for i in range(r + 1)],
                        [0 if i == 0 else (-2)**i for i in range(r + 1)]):
            previous = {(0, 0): Fraction(1)}
            for m in range(1, 7):
                previous = grow(previous, weights)
                expected = direct(weights, m)
                assert previous == expected, (weights, m, previous, expected)
                cases += 1
                slots += (r*m + 1) * (r*m + 2) // 2
    print("Moment polynomials:", cases, "triangular coefficient slots:", slots)


if __name__ == "__main__":
    check()
