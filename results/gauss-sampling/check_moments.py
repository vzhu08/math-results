"""Numerical sanity check of the cardinal-moment classification in HIGHER.md."""

import argparse
from decimal import Decimal, localcontext
from math import cos, pi


ZERO = Decimal(0)
ONE = Decimal(1)


def legendre(n, x):
    """Return P_n(x) and P_(n-1)(x) by the three-term recurrence."""
    previous, current = ZERO, ONE
    for j in range(1, n + 1):
        previous, current = current, ((2*j - 1)*x*current - (j - 1)*previous) / j
    return current, previous


def gauss_nodes(n, tolerance):
    nodes = []
    for j in range(1, n + 1):
        # The float is used only to initialize Newton iteration.
        x = Decimal(cos(pi * (j - 0.25) / (n + 0.5)))
        for _ in range(30):
            value, previous = legendre(n, x)
            derivative = n * (x*value - previous) / (x*x - 1)
            step = value / derivative
            x -= step
            if abs(step) <= tolerance:
                break
        else:
            raise ArithmeticError("Newton iteration did not converge for N={}, j={}".format(n, j))
        nodes.append(x)
    nodes.sort()
    if not all(-1 < x < 1 and abs(legendre(n, x)[0]) <= tolerance for x in nodes):
        raise ArithmeticError("Bad Legendre root or residual for N={}".format(n))
    if any(right - left <= tolerance for left, right in zip(nodes, nodes[1:])):
        raise ArithmeticError("Duplicate Legendre roots for N={}".format(n))
    return nodes


def cardinal_coefficients(nodes, i):
    """Return coefficients of L_i(T - (1 + T)u), in ascending powers of u."""
    terminal = nodes[-1]
    length = 1 + terminal
    coefficients = [ONE]
    for j, node in enumerate(nodes):
        if j == i:
            continue
        denominator = nodes[i] - node
        constant = (terminal - node) / denominator
        linear = -length / denominator
        product = [ZERO] * (len(coefficients) + 1)
        for power, coefficient in enumerate(coefficients):
            product[power] += constant * coefficient
            product[power + 1] += linear * coefficient
        coefficients = product
    return coefficients


def normal_case(n, k):
    if n == 1:
        return True
    if n == 3:
        return k in (1, 2, 4, 5)
    return k == 1 or (k % 2 == 0 and k <= n + 1)


def scan(max_nodes, max_order, precision):
    with localcontext() as context:
        context.prec = precision
        tolerance = ONE.scaleb(-precision + 35)
        signs = {}
        smallest = (ONE, None)
        for n in range(1, max_nodes + 1):
            nodes = gauss_nodes(n, tolerance)
            cardinals = [cardinal_coefficients(nodes, i) for i in range(n)]
            for k in range(1, max_order + 1):
                # The factor L^k is positive, so it can be omitted for sign checks.
                moments = [
                    sum((value / (k + power) for power, value in enumerate(poly)), ZERO)
                    for poly in cardinals
                ]
                if abs(sum(moments, ZERO) - ONE/k) > tolerance:
                    raise ArithmeticError("Moment sum failed for N={}, k={}".format(n, k))
                if min(map(abs, moments)) <= tolerance:
                    raise ArithmeticError("Insufficient precision for N={}, k={}".format(n, k))
                observed = tuple(value > 0 for value in moments)
                if all(observed) != normal_case(n, k):
                    raise AssertionError("Classification failed for N={}, k={}".format(n, k))
                signs[n, k] = observed
                for i, value in enumerate(moments, 1):
                    if abs(value) < smallest[0]:
                        smallest = (abs(value), (n, k, i))
        return signs, smallest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nodes", type=int, default=25)
    parser.add_argument("--orders", type=int, default=256)
    parser.add_argument("--digits", type=int, default=160)
    args = parser.parse_args()
    if args.nodes < 1 or args.orders < 1 or args.digits < 40:
        parser.error("Use positive node and order limits and at least 40 digits.")
    signs, _ = scan(args.nodes, args.orders, args.digits)
    confirmed, (smallest, where) = scan(args.nodes, args.orders, args.digits + 40)
    if signs != confirmed:
        raise AssertionError("The sign vectors changed at higher precision.")
    print("Checked {} (N, k) pairs and {} individual moments at {} and {} digits.".format(
        len(signs), sum(map(len, signs.values())), args.digits, args.digits + 40
    ))
    print("Smallest absolute normalized moment: {:.8E} at (N, k, i) = {}.".format(
        smallest, where
    ))
    print("All signs agree across precisions and all cases match the classification.")


if __name__ == "__main__":
    main()
