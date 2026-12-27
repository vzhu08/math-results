"""Small independent checks of the real and dyadic leaf error models."""
from fractions import Fraction as Q
from math import sqrt

from certificate import CENTER, EPS, SIGNS, apply, data, dot


def checks():
    if not __debug__:
        raise SystemExit("Assertions are required")
    L, R, P = data()
    # Signed adversary on the first output, obtained from exact power iterates.
    ids = [i for i, p in enumerate(P[0]) if p]
    coeff = [abs(P[0][i]) * (1 if s == "+" else -1)
             for i, s in zip(ids, SIGNS[0])]
    left, right = [L[i] for i in ids], [R[i] for i in ids]

    def signed(a, b, z):
        return [dot(row, [c * y for c, y in zip(coeff, apply(b, z))])
                for row in zip(*a)]

    x = [1] * 16
    for _ in range(12):
        x = signed(left, right, signed(right, left, x))
    y = signed(right, left, x)
    terms = [w * a * b for w, a, b in zip(coeff, apply(left, x), apply(right, y))]
    assert all(t > 0 for t in terms)
    rate2 = sum(terms)**2 / (dot(x, x) * dot(y, y))
    assert CENTER - EPS < rate2 < CENTER + EPS
    # Contract each of the 400 active products at depth two for x⊗x, y⊗y.
    xx, yy = [[[a * b for b in v] for a in v] for v in (x, y)]
    two = sum(c * d * dot(a, apply(xx, u)) * dot(b, apply(yy, v))
              for a, b, c in zip(left, right, coeff)
              for u, v, d in zip(left, right, coeff))
    assert two == sum(terms)**2
    print("depth   previous term     signed witness      certified upper")
    for k in (1, 2, 4, 8):
        print(f"{k:5d}   {(18*sqrt(2))**k:13.6g}      "
              f"{sqrt(rate2)**k:14.8g}      {sqrt(CENTER+EPS)**k:14.8g}")

    # Each summand on integer basis inputs has denominator dividing 16.
    assert all(isinstance(x, int) for row in L for x in row)
    assert all(4 % x.denominator == 0 for row in R + P for x in row)
    for p in P:
        assert any(z and z.denominator == 4 and any(x % 2 for x in a)
                   and any(y.denominator == 4 for y in b)
                   for a, b, z in zip(L, R, p))
    partials = [a[0] * b[0] * p for a, b, p in zip(L, R, P[0])]
    assert partials[47] == Q(1, 16) and sum(partials) == 1
    print("A=B=E11. Path 47 contributes 1/16. Full output is 1.")
    # A common perturbation cancels all denominators at every depth.
    for k in range(1, 9):
        assert (partials[47]**k).denominator == 16**k
        assert sum(partials)**k == 1


if __name__ == "__main__":
    checks()
