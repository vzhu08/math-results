"""Exact certificate for the mixed error exponent of DPS (2026), Table 1."""
from fractions import Fraction as Q
from math import log
from pathlib import Path

# Active terms in ascending order. Signs multiply |P|, not P.
SIGNS = {
    0:  "+-+-+-++++++-+---+-+",
    2:  "+--+-+---+--++++-++-",
    4:  "--+-+-+-++-+--------",
    6:  "-+-++++-+++++-++---+",
    9:  "--+--+--+-++-+-+-+-+",
    11: "+-++-+-+-++++-++-+-+",
    13: "-+++-+++++++----+--+",
    15: "--+-+---++-++---+---",
}
CENTER = Q("50.227682154149")
EPS = Q(1, 10**8)
PAD = Q(1, 10**5)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def apply(A, x):
    return [dot(row, x) for row in A]


def product(A, B):
    cols = list(zip(*B))
    return [[dot(row, c) for c in cols] for row in A]


def gram(rows, weights):
    return product(list(zip(*rows)), [[w * x for x in a] for a, w in zip(rows, weights)])


def below(A, cap, omit=None):
    """Check a strict spectral cap by exact positive pivots."""
    inds = [i for i in range(len(A)) if i != omit]
    M = [[Q(cap * (i == j) - A[i][j]) for j in inds] for i in inds]
    for i in range(len(M)):
        if M[i][i] <= 0:
            return False
        for j in range(i + 1, len(M)):
            r = M[j][i] / M[i][i]
            for k in range(i + 1, len(M)):
                M[j][k] -= r * M[i][k]
    return True


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def characteristic(G):
    # Newton identities via the Faddeev-LeVerrier recurrence.
    A = G
    coeff = [Q(1)]
    for n in range(1, len(G) + 1):
        c = -trace(A) / n
        coeff.append(c)
        A = product(G, [[v + c * (i == j) for j, v in enumerate(row)]
                        for i, row in enumerate(A)])
    return coeff


def certify(L, R, w, signs):
    assert len(w) == len(signs) and set(signs) == set("+-")
    signed = [a if s == "+" else -a for a, s in zip(w, signs)]
    Z = product(list(zip(*L)), [[t * y for y in r] for t, r in zip(signed, R)])
    Zt = list(zip(*Z))
    G = product(Z, Zt)
    assert trace(G) == 76
    q = [1] * 16
    for _ in range(18):
        q = apply(G, q)
    scale = max(map(abs, q))
    q = [a / scale for a in q]
    res = [a - CENTER * x for a, x in zip(apply(G, q), q)]
    assert dot(res, res) < EPS**2
    # The projection of q onto the top eigenspace is within EPS.
    # PAD covers both forms evaluated on q and Z^T q, respectively.
    x, y = apply(L, q), apply(R, apply(Zt, q))
    assert all(a * b * s > 0 and min(abs(a), abs(b)) > PAD
               for a, b, s in zip(x, y, signed))
    wa = [t * (abs(b) + PAD) / (abs(a) - PAD) for t, a, b in zip(w, x, y)]
    wb = [t * (abs(a) + PAD) / (abs(b) - PAD) for t, a, b in zip(w, x, y)]
    v = apply(Zt, q)
    assert below(gram(L, wa), 50, max(range(16), key=lambda i: abs(q[i])))
    assert below(gram(R, wb), 1, max(range(16), key=lambda i: abs(v[i])))
    return characteristic(G)


def data():
    lines = Path(__file__).with_name("dps.txt").read_text(encoding="ascii").splitlines()
    terms = [[int(i) for i in s.split()] for s in lines if s and not s.startswith("#")]
    assert len(terms) == 48 and all(len(t) == 48 for t in terms)
    return ([t[:16] for t in terms], [[Q(y, 4) for y in t[16:32]] for t in terms],
            list(zip(*[[Q(z, 4) for z in t[32:]] for t in terms])))


def check():
    if not __debug__:
        raise SystemExit("Assertions are required")
    L, R, P = data()
    assert all(dot(l, l) in (4, 16) and dot(r, r) == 2 for l, r in zip(L, R))
    poly = None
    old = 0
    for j, p in enumerate(P):
        ids = [k for k, a in enumerate(p) if a]
        l, r, w = [L[k] for k in ids], [R[k] for k in ids], [abs(p[k]) for k in ids]
        M = product(list(zip(*l)), [[p[k] * z for z in R[k]] for k in ids])
        for a, row in enumerate(M):
            for b, z in enumerate(row):
                assert z == (a // 4 == j // 4 and a % 4 == b // 4 and b % 4 == j % 4)
        old = max(old, sum(t * (4 if dot(a, a) == 16 else 2) for t, a in zip(w, l)))
        if j in SIGNS:
            c = certify(l, r, w, SIGNS[j])
            assert poly is None or c == poly
            poly = c
        else:
            d = [Q(1, 2) if dot(a, a) == 16 else Q(1) for a in l]
            assert below(gram(l, [t * a for t, a in zip(w, d)]), 8)
            assert below(gram(r, [t / a for t, a in zip(w, d)]), 4)
    assert old == 18
    print("4096 identities and all 16 outputs verified. Characteristic coefficients")
    print(" ".join(map(str, poly)))
    print("Squared rate in", CENTER - EPS, CENTER + EPS)
    print("Approximate exponent", log(CENTER, 16))


if __name__ == "__main__":
    check()
