"""Numerical illustrations for ONLINE.md, with endpoint quadrature bounds."""
import math


def gain(a):
    """Return r(a)-a. Write z=log(r/a) and bisect in z."""
    if not a:
        return 0.0

    def rate(z):
        return a * ((z-1)*math.exp(z)+1)

    lo, hi = 0., 1.
    while rate(hi) < 1.:
        hi *= 2
    for _ in range(56):
        mid = (lo+hi)/2
        if rate(mid) < 1.:
            lo = mid
        else:
            hi = mid
    return a*math.expm1((lo+hi)/2)


def row(lam, steps=8192):
    """Bound the integral using monotonicity, ignoring floating point errors."""
    unrestricted = gain(lam/2)
    total = math.fsum(gain(lam*i/steps) for i in range(1, steps))
    lower = total/steps
    upper = (total+gain(lam))/steps
    assert 0 < lower < upper < unrestricted
    print("%8g  %11.6f   %11.6f  %11.6f   %8.6f  %8.6f" %
          (lam, unrestricted, lower, upper, lower/unrestricted, upper/unrestricted))


if __name__ == "__main__":
    print("  lambda  unrestricted    online lo    online hi   ratio lo  ratio hi")
    for value in (0.001, 0.01, 0.1, 1, 10, 100, 10000):
        row(value)
