"""Second A110128 check, ordinary derivatives, Python integers only."""
import ast
import hashlib
import math
import sys
from pathlib import Path


def read_operator(path):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == (
        "d07d3c7576d3749b31a56250408400f094ef5dfe7e5192558a42d436656074dc")
    # Parse as a commutative expression in n and Sn. Never execute the input.
    def parse(node):
        if isinstance(node, (ast.Constant, ast.Num)):
            value = ast.literal_eval(node)
            assert type(value) is int
            return {(0, 0): value}
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return {k: -z for k, z in parse(node.operand).items()}
        if isinstance(node, ast.Name):
            return {{"Sn": (1, 0), "n": (0, 1)}[node.id]: 1}
        assert isinstance(node, ast.BinOp)
        a, b = parse(node.left), parse(node.right)
        if isinstance(node.op, ast.Pow):
            ((i, j), c), = a.items()
            assert len(b) == 1 and b[0, 0] >= 0
            k = b[0, 0]
            return {(k*i, k*j): c**k}
        if isinstance(node.op, ast.Mult):
            out = {}
            for (i, j), c in a.items():
                for (u, v), d in b.items():
                    key = (i+u, j+v)
                    out[key] = out.get(key, 0) + c*d
            return out
        assert isinstance(node.op, (ast.Add, ast.Sub))
        sign = 1 if isinstance(node.op, ast.Add) else -1
        for ij, c in b.items():
            a[ij] = a.get(ij, 0) + sign*c
        return a

    data = parse(ast.parse(raw.decode("ascii").replace("^", "**"), mode="eval").body)
    assert {i for i, j in data} == set(range(25)) and max(j for i, j in data) == 64
    print("Nonzero terms", sum(c != 0 for c in data.values()))
    # Newton coefficients of P_i(x-i) in the falling factorials of x.
    out = [[0]*25 for _ in range(65)]
    for i in range(25):
        p = [data.get((i, j), 0) for j in range(65)]
        values = [sum(c*(x-i)**j for j, c in enumerate(p)) for x in range(65)]
        for k in range(65):
            out[k][24-i], r = divmod(values[0], math.factorial(k))
            assert r == 0
            values = [y-x for x, y in zip(values, values[1:])]
    return out


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def add(*polys):
    out = [0]*max(map(len, polys))
    for p in polys:
        for i, c in enumerate(p):
            out[i] += c
    return trim(out)


def mul(p, q, *rest):
    out = [0]*(len(p)+len(q))
    for j, c in enumerate(q):
        if c:
            for i, v in enumerate(p):
                out[i+j] += c*v
    return mul(trim(out), *rest) if rest else trim(out)


def divide(p, q):
    p = p[:]
    out = [0]*(len(p)-len(q)+1)
    while p:
        assert len(p) >= len(q)
        a, r = divmod(p[-1], q[-1])
        assert r == 0
        j = len(p)-len(q)
        out[j] = a
        for i, c in enumerate(q):
            p[i+j] -= a*c
        trim(p)
    return out


def euler(p):
    return trim([i*c for i, c in enumerate(p)])


def rows():
    # Change coordinates from (I,J,Eu,Ev,Ew,1) to (B,J,Eu,Ev,Ew,1).
    # Each entry below is a numerator over the product of the listed factors.
    t, r, c, h, l, f = [0, 1], [0, 0, 1], [1, 0, 1], [1, 1], [-1, 1], [-1, 2, 1]
    D = mul([2], r, t, l, l, h, c, c, f)

    def clear(p, *factors):
        return mul(p, divide(D, mul([1], *factors)))

    H = [
        [clear([-1, 1, -3, 3, 3, 9, -3, -1], r, h, c, c),
         clear(mul(h, [1, -1, 2]), t, c),
         clear(mul(h, h, h, [-1, 1, -4, 2, 1, -3]), r, t, l, c, c, f),
         clear(mul([2], [-3, -1, -5, 1, 5, 13, 1, 3, 2]), r, t, h, c, c, f),
         clear(mul(l, h, h, [1, -1, 3, 1]), [2], t, r, c, c), clear([2], t)],
        [[], clear([-2, 0, -5, 0, -1, 0, -2], r, c, c), [],
         clear([2, 0, 4], r, c, c), clear([-1, 0, -3], r, c, c), []],
        [[], [], clear([1, -2, -1], t, l, l), [], [], clear(f, l, h)],
        [[], [], [], clear([2], r), [], mul(D, [2])],
        [[], [], [], [], clear([-1], r), clear([-2], l, h)],
        [[] for _ in range(6)],
    ]
    return D, H


def check(path):
    operator = read_operator(path)
    D, H = rows()
    delta = add(D, euler(D))
    # W/D^k represents t^k times the ordinary kth derivative of B.
    W = [[1], [], [], [], [], []]
    Z = [[] for _ in W]
    for k, q in enumerate(operator):
        Z = [add(mul(z, D), mul(w, q)) for z, w in zip(Z, W)]
        if k < 64:
            correction = mul(delta, [-k])
            W = [add(mul(euler(w), D), mul(w, correction),
                     *(mul(W[i], H[i][j]) for i in range(j+1)))
                 for j, w in enumerate(W)]
    assert not any(Z[:-1])
    p = Z[-1]
    for _ in range(64):
        p = divide(p, D)
    print("Scalar degree", len(p)-1)
    assert len(p) <= 24
    print("Scalar polynomial SHA256", hashlib.sha256(str(p).encode()).hexdigest())
    return p


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check(Path(sys.argv[1]))
