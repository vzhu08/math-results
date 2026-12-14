"""Exact score bases and numerical tests for changing projections."""
from fractions import Fraction
from itertools import product
from math import comb, exp, factorial, fsum, sqrt


def scores():
    checks = 0
    for r in range(1, 6):
        D = r + 2
        for v in product((-1, 0, 1), repeat=r+1):
            def f(k):
                return v[k] if k <= r else 0
            a = f(1) - f(0)
            d = [sum((-1)**(j-l)*comb(j, l)*f(l) for l in range(j+1))
                 for j in range(D+1)]
            assert any(d[2:]) == any(v)
            for n in range(2*D + 1):
                q = [f(j)-f(j-1)-a for j in range(2, D+1)]
                assert all(q[j-2] == sum(comb(j-1, k-1)*d[k]
                                          for k in range(2, j+1))
                           for j in range(2, D+1))
                low = sum(q[j-2]*(n >= j) for j in range(2, D))
                low += q[-1]*max(n-D+1, 0)
                assert low == f(n)-f(0)-a*n
                assert sum((f(j)-f(j+1))*(n <= j) for j in range(r+1)) == f(n)
                checks += 1
    print(checks, "exact basis comparisons")


def matrix_tests():
    # Test the near-zero scale x^(j/2) d_j on a polynomial grid.
    small = 0
    for r in (1, 2, 3, 4):
        D = r+2
        for k in range(2, D+1):
            # Unit d_k, all other d_j (j>=2) zero. Solve terminal zeros.
            a = -comb(D-1, k-1)
            b = -D*a-comb(D, k)
            f = [b+a*t+comb(t, k) for t in range(r+1)]
            for p in (2, 5, 10, 30):
                x = Fraction(1, p*p)
                for scale in (0, 1, 2, 4):
                    y = scale*x
                    for m in range(2, D+1):
                        h = sum(y**t / factorial(t) * sum(
                            (-1)**(m-l)*comb(m, l)*f[t+l]
                            for l in range(min(m, r-t)+1)) for t in range(r+1))
                        err = abs(float(h)*exp(-float(y))-(m == k))*p**(k-m)
                        assert err <= 1e4/p
                        small += 1
    print(small, "near-zero finite difference comparisons")

    # Normalize a single large-intensity cross term by the two
    # matching components of the weights and by the overlap.
    large = 0
    worst = {}
    for x in (10, 30, 100, 300):
        for y in (x, x+1, x+10, 2*x):
            for z in (.01*x, .5*x, .9*x, x-1, x):
                rho = z/sqrt(x*y)
                for k, l in product(range(5), repeat=2):
                    if k == l:
                        continue
                    t = fsum((x-z)**(k-c)*(y-z)**(l-c)*z**c /
                             (factorial(k-c)*factorial(l-c)*factorial(c))
                             for c in range(min(k, l)+1))
                    value = (exp(z-(x+y)/2)*t -
                             exp(-(x+y)/2)*x**k*y**l/(factorial(k)*factorial(l)))
                    ratio = abs(value)/(rho*sqrt(x**k*y**l))
                    assert ratio*sqrt(x) <= 10
                    worst[x] = max(worst.get(x, 0), ratio)
                    large += 1
    print(large, "off-diagonal covariance checks", worst)


if __name__ == "__main__":
    scores()
    matrix_tests()
