"""Check the real coordinate formulas against the torus phases over Q."""
from fractions import Fraction as Q


def triple(x, y, z):
    r = x*x + y*y
    t = (r + z*z + 3) * Q(1, 4)
    p = t*t - r
    h = (x*x-y*y)*(t-2) + 2*x*y*z - x*(r-2*t) - y*z*t
    j = 2*x*y*(t-2) - (x*x-y*y)*z - x*z*t + y*(r-2*t)
    return p, h, j


def circle(m):
    return Q(1-m*m, 1+m*m), Q(2*m, 1+m*m)


def check():
    # Clearing (1+m^2)^4(1+n^2)^4 gives degree <= 8 in each.
    for m in range(-4, 5):
        a, b = circle(m)
        for n in range(-4, 5):
            c, d = circle(n)
            rho = 2+c
            p, h, j = triple(rho*a, rho*b, d)
            # rho^2 (exp(i(2 theta - phi)) - exp(i(phi - theta)))
            h0 = rho**2 * ((a*a-b*b)*c + 2*a*b*d - a*c - b*d)
            j0 = rho**2 * (2*a*b*c - (a*a-b*b)*d - a*d + b*c)
            if (p, h, j) != (0, h0, j0):
                raise ArithmeticError((m, n, p, h-h0, j-j0))
        if sum(q*q for q in triple(0, 0, m)) != Q((m*m+3)**4, 256):
            raise ArithmeticError(m)
    print("81 phase pairs and 9 axis points agree exactly")


if __name__ == "__main__":
    check()
