"""Integer certificate for the initial ranges of the Stanley inequalities."""

from math import factorial


def root(a):
    lo, hi = 0, a + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid * mid <= a:
            lo = mid
        else:
            hi = mid
    return lo


def coeffs(i, bound):
    a = [1] + [0] * bound
    extra = {1 + 2 * i, 2, 4, 6, 7 - 2 * i}
    for j in range(1, bound + 1):
        for _ in range(1 + (j % 8 in extra)):
            for k in range(j, bound + 1):
                a[k] += a[k - j]
    return a


def taylor(u, upper):
    # Numerator over 420! * 1000^420. Double the last term for the upper bound.
    total = 1 + upper
    weight = 1
    for j in range(420, 0, -1):
        weight *= 1000 * j
        total = u * total + weight
    return total


def check():
    denom = factorial(420) * 1000**420
    for i in (0, 1):
        a = coeffs(i, 999)
        worst = (10**9, 0)
        for n in range(1 + i, 1000):
            # Use 1.4142 < sqrt(2) in both directions.
            factor = 20000 + (2 * i - 1) * 14142
            lhs = 1536 * n**2 * a[n]**2 * factor * denom
            u = root((42768200 + 300 * i) * n) + i
            rhs = 130000 * taylor(u, i)
            low, high = (lhs, rhs) if i == 0 else (rhs, lhs)
            if 1001 * low >= 1000 * high:
                raise ArithmeticError((i, n))
            worst = min(worst, (10**6 * (high - low) // low, n))
        print(i, "checked", 999 - i, "minimum margin ppm and index", worst)


if __name__ == "__main__":
    check()
