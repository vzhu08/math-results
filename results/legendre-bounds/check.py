"""High-precision checks for the phase proof in research/legendre/README.md."""

from decimal import Decimal as D, localcontext
from math import cos, factorial, pi as float_pi


ZERO, ONE = D(0), D(1)
DIGITS = 80
TOLERANCE = D("1e-68")


def arctan_series(x):
    total = term = x
    k = 1
    while abs(term) > TOLERANCE:
        term *= -x*x
        total += term / (2*k + 1)
        k += 1
    return total


def sine_cosine(x):
    sine = term = x
    k = 1
    while abs(term) > TOLERANCE:
        term *= -x*x / ((2*k)*(2*k + 1))
        sine += term
        k += 1
    cosine = term = ONE
    k = 1
    while abs(term) > TOLERANCE:
        term *= -x*x / ((2*k - 1)*(2*k))
        cosine += term
        k += 1
    return sine, cosine


def recurrence(n, x, previous, current):
    for k in range(2, n + 1):
        previous, current = current, ((2*k - 1)*x*current - (k - 1)*previous) / k
    return current, previous


def pn_and_derivative(n, x):
    value, previous = recurrence(n, x, ONE, x)
    return value, n*(previous - x*value)/(1 - x*x)


def gauss_rule(n):
    positive = []
    for j in range(1, n//2 + 1):
        x = D(cos(float_pi * (j - 0.25)/(n + 0.5)))
        for _ in range(24):
            value, derivative = pn_and_derivative(n, x)
            step = value / derivative
            x -= step
            if abs(step) < TOLERANCE:
                break
        else:
            raise ArithmeticError("Newton iteration did not converge for n={}, j={}".format(n, j))
        positive.append(x)
    nodes = [-x for x in positive] + ([ZERO] if n % 2 else []) + positive[::-1]
    weights = []
    for x in nodes:
        p, derivative = pn_and_derivative(n, x)
        assert abs(p) < 1000*TOLERANCE
        weights.append(2 / ((1 - x*x)*derivative**2))
    assert all(a < b for a, b in zip(nodes, nodes[1:]))
    assert abs(sum(weights) - 2) < 1000*TOLERANCE
    return nodes, weights


def circle_derivatives(n, x, pi):
    """Recover B, B', B'' via P_n and Ferrers Q_n recurrences at x > 0."""
    v = 1 - x*x
    p, dp = pn_and_derivative(n, x)
    q0 = ((1 + x)/(1 - x)).ln()/2
    q, q_prev = recurrence(n, x, q0, x*q0 - 1)
    dq = n*(q_prev - x*q)/v
    ddp = (2*x*dp - n*(n + 1)*p)/v
    ddq = (2*x*dq - n*(n + 1)*q)/v
    c = q*q + (pi*pi/4)*p*p
    cx = 2*q*dq + (pi*pi/2)*p*dp
    cxx = 2*(dq*dq + q*ddq) + (pi*pi/2)*(dp*dp + p*ddp)
    dc = -cx/(2*x)
    ddc = cxx/(4*x*x) - cx/(4*x**3)
    f = ((2*n + 1)/pi)**2
    b = v - f*v*v*c*c
    db = 1 - 2*f*v*c*c - 2*f*v*v*c*dc
    ddb = -2*f*c*c - 8*f*v*c*dc - 2*f*v*v*(dc*dc + c*ddc)
    assert abs(p*dq - q*dp - 1/v) < 10000*TOLERANCE
    return b, db, ddb


def center(n, pi):
    j = n//2
    coefficient = D(factorial(2*j) // factorial(j)**2) / (4**j)
    kappa = D(n) + D("0.5")
    if n % 2:
        a = 2*kappa/(pi*(2*j + 1)**2*coefficient**2)
    else:
        a = pi*kappa*coefficient**2/2
    return 1 - a*a, kappa*a/D(n*(n + 1)).sqrt()


def verify(n, pi):
    kappa = D(n) + D("0.5")
    h = pi/kappa
    sine_h, _ = sine_cosine(h)
    sine_half, cosine_half = sine_cosine(h/2)
    sinc = sine_h/h
    tanc = sine_half/(cosine_half*(h/2))
    nodes, weights = gauss_rule(n)
    deficits = [1 - x*x - (w/h)**2 for x, w in zip(nodes, weights)]
    center_deficit, d = center(n, pi)
    assert all(0 < b <= center_deficit + TOLERANCE for b in deficits)
    assert center_deficit < 1/(4*kappa*kappa)
    _, next_d = center(n + 2, pi)
    center_quotient = D((2*n + 5)**4*(n + 1)**5*n)/((2*n + 1)**4*(n + 2)**5*(n + 3))
    assert abs((next_d/d)**2 - center_quotient) < TOLERANCE
    for x in (D("0.1"), D("0.5"), D("0.8")) + tuple(nodes[-min(2, n//2):] if n > 1 else []):
        if x <= 0:
            continue
        b, db, ddb = circle_derivatives(n, x, pi)
        assert 0 < b < center_deficit and 0 < db < b/(1 - x*x) < 1 and ddb < 0
    secondary = [-ONE]
    for w in weights:
        secondary.append(secondary[-1] + w)
    midpoints = [(a + b)/2 for a, b in zip(secondary, secondary[1:])]
    assert all(a < x < b for a, x, b in zip(secondary, nodes, secondary[1:]))
    node_fourth, intermediate_fourth, moment_excess = [], [], []
    for x, z in zip(nodes, midpoints):
        if not x:
            continue
        ratio = x/z
        assert 1 < ratio < tanc
        if abs(x) <= D("0.8"):
            assert abs(ratio - (1 + h*h/12 + h**4/120)) < h**6
            node_fourth.append((ratio - 1 - h*h/12)/h**4)
    suffix_moment = ZERO
    for j in range(n - 1, 0, -1):
        suffix_moment += 2*nodes[j]*weights[j]
        zbar = secondary[j]
        moment_ratio = suffix_moment / (1 - zbar*zbar)
        assert 1 < moment_ratio < tanc
        if not n % 2 and j == n//2:
            moment_excess.append((moment_ratio - 1)*kappa*kappa)
        xbar = (nodes[j - 1] + nodes[j])/2
        if not xbar:
            assert abs(zbar) < TOLERANCE
            continue
        ratio = xbar/zbar
        assert sinc < ratio < 1
        if max(abs(nodes[j - 1]), abs(nodes[j])) <= D("0.8"):
            assert abs(ratio - (1 - h*h/6 + h**4/120)) < h**6
            intermediate_fourth.append((ratio - 1 + h*h/6)/h**4)
    return kappa*kappa*center_deficit, node_fourth, intermediate_fourth, moment_excess


def main():
    with localcontext() as context:
        context.prec = DIGITS
        pi = 16*arctan_series(ONE/5) - 4*arctan_series(ONE/239)
        degrees = list(range(1, 41)) + [64, 128, 256, 384]
        for n in degrees:
            circle, node, intermediate, moment = verify(n, pi)
            if n < 40:
                continue
            print("n={:3d}  circle={:.10f}  node fourth=[{:.10f}, {:.10f}]"
                  "  intermediate fourth=[{:.10f}, {:.10f}]  moment={:.10f}".format(
                      n, circle, min(node), max(node), min(intermediate), max(intermediate), moment[0]
                  ))
        print("All strict inequalities and compact fourth-order checks passed"
              " for {} degrees at {} decimal digits.".format(len(degrees), DIGITS))
        print("Expected limits: circle 0.25, fourth-order 1/120 = {:.10f}, moment {:.10f}."
              .format(ONE/120, pi*pi/12))


if __name__ == "__main__":
    main()
