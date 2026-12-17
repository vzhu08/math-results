"""Construct and test the sparse one-hidden-layer network using integer weights.

A clause contains three signed, one-based indices. The first m variables
are universal. Inputs in order are p, q, the m+k variables and y_0,...,y_m.
Each returned row gives (sparse weights, bias, output-1 weight, output-2 weight).
"""
from fractions import Fraction as Q
from itertools import product


def network(m, k, clauses):
    n = m + k
    y = n + 2
    M = n + len(clauses) + 1 + m
    rows = []

    def emit(coef, bias, terms, first=0):
        weights = {}
        for i, w in terms:
            weights[i] = weights.get(i, 0) + w
        weights = tuple(sorted((i, w) for i, w in weights.items() if w))
        assert len(weights) <= 3 and abs(bias) <= 4
        assert all(abs(w) <= 4 and 0 <= i <= y + m for i, w in weights)
        for j in range(abs(coef)):
            rows.append((weights, bias, first if j == 0 else 0, 1 if coef > 0 else -1))

    def ramp(coef, bias, terms):
        emit(coef, bias, terms)
        emit(-coef, bias - 1, terms)

    def box(lo, hi, bias, terms):
        ramp(2, lo - bias, [(i, -w) for i, w in terms])
        ramp(2, bias - hi, terms)

    for s in (-1, 1):
        emit(2*s, 0, [(0, s)])
        emit(4, 0, [(0, s)], 1)
        emit(8, 0, [(1, s)], -1)
        emit(-3, 0, [(0, s), (1, 2*s)])
        emit(-3, 0, [(0, s), (1, -2*s)])
    for i in range(2, 2+n):
        emit(2, 1, [])
        for a, b, w in [(-2, 1, 1), (4, 0, 1), (-2, -1, 2), (4, -1, 1), (-2, -2, 1)]:
            emit(a, b, [(i, w)])
    for clause in clauses:
        assert len(clause) == 3 and all(1 <= abs(t) <= n for t in clause)
        box(1, 3, sum(t < 0 for t in clause),
            [(abs(t)+1, 1 if t > 0 else -1) for t in clause])
    box(0, 1, 0, [(y+m, 1)])
    for i in range(m):
        box(0, 0, 0, [(y+i, 2), (y+i+1, -1), (i+2, -1)])
    box(0, 0, -1, [(0, 1), (y, -1)])
    ramp(-2, 1, [(0, -1)])
    ramp(-2*M, 0, [(0, -1)])
    ramp(-2, -2, [(0, 1)])
    assert len(rows) == 40 + 16*n + 8*(len(clauses)+m+2) + 4*(M+2)
    return rows


def evaluate(rows, z):
    u = v = 0
    for weights, b, a, c in rows:
        h = max(0, b + sum(w*z[i] for i, w in weights))
        u += a*h
        v += c*h
    return u, v


def formula(m, k, clauses, z):
    p, q = z[:2]
    x, y = z[2:2+m+k], z[2+m+k:]
    A = abs(p) - abs(q)
    B = p + 2*A - 3*max(0, 2*A - abs(p))
    r = lambda t: min(1, max(0, t))
    W = sum(min(1, abs(t), abs(t-1)) for t in x)
    for clause in clauses:
        t = sum(x[i-1] if i > 0 else 1-x[-i-1] for i in clause)
        W += r(max(1-t, t-3))
    W += r(max(-y[-1], y[-1]-1))
    W += sum(r(abs(2*y[i]-y[i+1]-x[i])) for i in range(m))
    M = len(x) + len(clauses) + m + 1
    H = B + W + r(abs(p-1-y[0])) - r(1-p) - M*r(-p) - r(p-2)
    return A, 2*H


def check():
    # Repeated, tautological and mixed clauses. Test exact rational inputs.
    count = 0
    for m, k, clauses in [(0, 0, []), (0, 1, [(1, 1, 1)]),
                          (1, 1, [(1, -2, -2), (-1, 2, 2)]),
                          (3, 0, [(-1, -1, -1), (1, 2, -2), (2, 3, -1)])]:
        rows = network(m, k, clauses)
        for j in range(401):
            z = [Q((j*(i*7+1) + i*i) % 61 - 25, 5) for i in range(3+2*m+k)]
            assert evaluate(rows, z) == formula(m, k, clauses, z)
            count += 1
    # Universal and existential bits must agree in each of three positions.
    clauses = [(s*i, -s*(i+3), -s*(i+3)) for i in (1, 2, 3) for s in (-1, 1)]
    rows = network(3, 3, clauses)
    for u in product((0, 1), repeat=3):
        for t in [Q(0), Q(1, 2), Q(1)]:
            y = [t]
            for bit in reversed(u):
                y.insert(0, (y[0]+bit)/2)
            p = 1 + y[0]
            assert evaluate(rows, [p, 0, *u, *u, *y]) == (p, 0)
            assert evaluate(rows, [-2*p, p] + [6]*6 + [3]*4) == (p, 0)
            count += 2
    print(count, "exact network comparisons and anchor checks passed")


if __name__ == "__main__":
    check()
