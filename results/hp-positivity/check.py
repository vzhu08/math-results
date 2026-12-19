"""Exact check of Lemma 2 for p <= 41. Run with Python 3.8 or newer."""
from math import comb


def coefficients(p):
    def leg(n, k):
        if 0 <= k <= n:
            return (-1) ** (n - k) * comb(n, k)
        return 0

    return [
        p + 9 * k - 5 * (
            p * leg(p, k) + k * leg(p - 1, k - 1)
            + (p - k) * leg(p - 1, k)
        )
        for k in range(p + 1)
    ]


def count(row, depth=0):
    if min(row) >= 0:
        return 1
    if depth >= 4:
        raise ArithmeticError("uncertified interval")
    left, right = [], []
    while row:
        shift = len(row) - 1
        left.append(row[0] << shift)
        right.append(row[-1] << shift)
        row = [a + b for a, b in zip(row, row[1:])]
    return count(left, depth + 1) + count(right[::-1], depth + 1)


def main():
    # 30 H_3 = 3 (1-t)(10t-1)^2 in the cubic Bernstein basis.
    if coefficients(3) != [3, -18, 81, 0]:
        raise ArithmeticError("cubic identity failed")
    total = sum(count(coefficients(p)) for p in range(1, 42) if p != 3)
    if total != 268:
        raise ArithmeticError(total)
    print("40 degrees certified on 268 intervals plus the cubic identity")


if __name__ == "__main__":
    main()
