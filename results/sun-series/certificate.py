"""Rational differential identities for Sun's (5.9). Python 3, SymPy 1.14.0."""
import sympy as sp

s, x = sp.symbols("s x")
c = sp.Rational(3, 8)
K = s * (s - c)
a = s * (1 - s)**2 / 324
P = K * ((x + a)**2 + 4*x**3)


def first():
    r = s*(5*s - 3) / 972
    q = s**2*(8*s - 3)*(17*s - 3) / 104976
    A = s*(3*s**2 + 86*s + 51) / (216*(3*s - 1))
    B = -s*(272*s**2 - 117*s + 90) / 104976
    D = -s / 108
    h = -(9*s**3 + 1535*s**2 - 413*s - 51) / (144*(3*s - 1)**2*(8*s - 3))
    return 6, r, q, A, B, D, h


def second():
    r = -(s - 1)**2*(1157*s**3 - 1170*s**2 + 621*s - 108) / (
        1620*s*(7*s + 3)**2)
    q = (s - 1)**3*(s + 3)*(8*s - 3)*(3343*s**3 - 4230*s**2 + 999*s + 108) / (
        145800*s*(7*s + 3)**3)
    A = -(s - 1)*(117*s**3 - 380*s**2 - 579*s - 18) / (
        180*(3*s - 1)*(7*s + 3))
    B = -(s - 1)**2*(374416*s**7 + 636915*s**6 - 1977906*s**5
                      - 2548440*s**4 + 1706562*s**3 - 146367*s**2
                      - 60264*s - 2916) / (145800*s**2*(7*s + 3)**4)
    D = (s - 1)**2*(91*s**2 - 48*s + 9) / (30*s*(7*s + 3)**2)
    h = -(513*s**3 - 1013*s**2 + 75*s + 81) / (72*(3*s - 1)**2*(8*s - 3))
    return -10, r, q, A, B, D, h


def zero(expr):
    # Clear denominators and compare coefficients over Q, with no evaluation.
    n, d = sp.together(expr).as_numer_denom()
    if sp.Poly(d, x, s, domain=sp.QQ).is_zero:
        raise ValueError("zero denominator")
    if not sp.Poly(n, x, s, domain=sp.QQ).is_zero:
        raise ValueError("nonzero coefficient")


def verify(section):
    m, r, q, A, B, D, h = section()
    zero(P.subs(x, r) - m*q**2)
    R = A + q / (x - r)
    S = B + D*x - q * sp.diff(r, s) / (x - r)
    zero(2*P*(sp.diff(R, s) - sp.diff(S, x) - h)
         - R*sp.diff(P, s) + S*sp.diff(P, x))
    if section is second:
        if not abs(r.subs(s, c*4/3)) < sp.Rational(1, 16) < abs(r.subs(s, -c*4/3)):
            raise ValueError("crossing test")
    return h


if __name__ == "__main__":
    h1 = verify(first)
    h2 = verify(second)
    zero(-504*h1 - 360*h2 - (103 - 357*c/2 + 357*c*(1-c)/(2*(s-c))))
    print("Both section and differential identities, crossing test and target combination passed.")
