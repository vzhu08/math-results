"""Exact operator check for A110128. Run with assertions enabled."""
import hashlib
import re
import sys
from math import comb
from pathlib import Path

import sympy as S
from flint import fmpz_poly as Z

t = S.Symbol("t")
T = Z([0, 1])


def operators(directory):
    raw = (directory / "op110128.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == (
        "d07d3c7576d3749b31a56250408400f094ef5dfe7e5192558a42d436656074dc")
    expr = b"".join(raw.split()).decode("ascii")
    maple = (directory / "ResPermsRM.txt").read_bytes()
    procedure = maple.split(b"Ope22KKv:=proc(n,Sn):")[1].lstrip()
    assert procedure.startswith(b"[")
    assert b"".join(procedure[1:].split(b",")[0].split()).decode("ascii") == expr

    # Split shift terms, then polynomial terms. Consume the entire source.
    polys = {}
    for j in range(24, -1, -1):
        if j:
            assert expr[0] == "("
            end = ")*Sn" + (f"^{j}" if j > 1 else "")
            chunk, expr = expr[1:].split(end, 1)
            if j > 1:
                assert expr[0] == "+"
                expr = expr[1:]
        else:
            chunk = expr
        p = {}
        for token in re.findall(r"[+-]?[^+-]+", chunk):
            match = re.fullmatch(r"([+-]?\d+)(\*n(?:\^(\d+))?)?", token)
            c, var, power = match.groups()
            k = int(power) if power else int(bool(var))
            assert k not in p
            p[k] = int(c)
        assert "".join(re.findall(r"[+-]?[^+-]+", chunk)) == chunk
        polys[j] = Z([p.get(i, 0) for i in range(max(p) + 1)])
    assert max(p.degree() for p in polys.values()) == 64
    # Sum_j t^(24-j) P_j(theta-j) with coefficients on the left.
    return [sum(T**(24-j) * sum(p[i] * comb(i, k) * (-j)**(i-k)
                                for i in range(k, p.degree()+1))
                for j, p in polys.items()) for k in range(65)]


def system():
    r = t**2
    c, g, h = 1+r, 1-r, (1+t)**2
    m = 2*r*c
    b, A = -2*g/m, (h**2-2*g)/m
    u, v, w = (1+t)/(t*(1-t)), 1/r, -g/(2*r)
    hp, gp, mp, bp, Ap, up, vp = (
        S.diff(x, t) for x in (h, g, m, b, A, u, v))

    # Columns correspond to I, J, Eu, Ev, Ew, 1 in the proof.
    matrix = S.zeros(6)
    k = h*(mp/m-2*hp/h)
    matrix[0, :] = S.Matrix([[
        -Ap, k, (Ap-up)/(A-u),
        (vp-Ap-4*hp/m)/(A-v), (2*g*hp/m-2*h*gp/m)/(A-w), 0]])
    matrix[1, :] = S.Matrix([[
        0, -mp/(2*m)-bp, 0, 2*mp/m**2, -g*mp/m**2+2*gp/m, 0]])
    for j, x in enumerate((u, v, w), 2):
        matrix[j, j] = -S.diff(x, t)
        matrix[j, 5] = -S.diff(x, t)/x
    base = S.Matrix([[h**2/m, h, 0, 1, 0, 0]])/t
    return base, t*matrix


def convert(poly):
    return Z([int(z) for z in reversed(S.Poly(poly, t, domain=S.ZZ).all_coeffs())])


def reduce_operator(operator):
    base, matrix = system()
    fractions = [S.fraction(S.cancel(f)) for f in list(base) + list(matrix)]
    common = S.lcm([q for p, q in fractions])
    D = convert(common)
    print("Denominator", S.factor(common))
    data = [convert(p*S.div(common, q, t, domain=S.ZZ)[0]) for p, q in fractions]
    for x, (p, q) in zip(data, fractions):
        assert x*convert(q) == D*convert(p)
    V = data[:6]
    M = [data[6*i:6*i+6] for i in range(1, 7)]
    TD, TDp = T*D, T*D.derivative()
    R = [Z() for _ in V]
    for k, op in enumerate(operator):
        R = [D*x + op*y for x, y in zip(R, V)]
        if k+1 < len(operator):
            V = [TD*y.derivative()-(k+1)*TDp*y + sum(
                V[i]*M[i][j] for i in range(6)) for j, y in enumerate(V)]
    print("Remainder degrees", [x.degree() for x in R])
    assert all(x == 0 for x in R[:-1])
    quotient, remainder = divmod(R[-1], D**len(operator))
    print("Scalar degrees", quotient.degree(), remainder.degree())
    assert remainder == 0 and quotient.degree() < 24
    return quotient


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    reduce_operator(operators(Path(sys.argv[1])))
