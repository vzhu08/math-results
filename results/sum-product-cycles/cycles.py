"""Boyer 6a restricted family. Python 3.12 and SymPy 1.14.0, assertions on."""
from math import factorial, gcd
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

import sympy as sp
from sympy.polys.matrices import DomainMatrix

V = range(6)
PAIRS = [(0, 1), (2, 3), (4, 5)]
T = sp.Symbol('T')


def cycle(i, j, k, x, y, z):
    return (6*i+x, 6*i+z, 6*j+z, 6*j+y, 6*k+y, 6*k+x)


def heads():
    group = [p for p in permutations(V)
             if all(p[i]//2 == p[j]//2 for i, j in PAIRS)]
    assert len(group) == 48
    seen = set()
    choices = [[cycle(i, j, k, i, j, z) for k, z in product(V, repeat=2)
                if k not in (i, j) and z not in (i, j)] for i, j in PAIRS]
    for h in product(*choices):
        if len(set(sum(h, ()))) != 18 or frozenset(map(frozenset, h)) in seen:
            continue
        for p in group:
            seen.add(frozenset(frozenset(6*p[e//6]+p[e%6] for e in c) for c in h))
        yield h


def layouts():
    by = defaultdict(list)
    for r in combinations(V, 3):
        for c in permutations(V, 3):
            seq = cycle(*r, *c)
            for e in seq:
                by[e].append(seq)

    def fill(free):
        if not free:
            yield ()
            return
        for seq in by[min(free)]:
            if free.issuperset(seq):
                for tail in fill(free.difference(seq)):
                    yield (seq,) + tail

    for h in heads():
        for tail in fill(set(range(36)).difference(*h)):
            for p in permutations(V):
                if any(p[i] == i or p[p[i]] != i for i in V):
                    continue
                anti = {6*i+p[i] for i in V}
                if all(len(anti.intersection(c[::2])) == len(anti.intersection(c[1::2]))
                       for c in h+tail):
                    yield h+tail, p


def rows(p):
    return ([list(range(6*i, 6*i+6)) for i in V] +
            [list(range(i, 36, 6)) for i in V] +
            [[7*i for i in V], [6*i+p[i] for i in V]])


def pairs(h, lines):
    # Eliminate the six log products from the line equations.
    n = sp.Matrix([[len(set(seq).intersection(row))//2 for seq in h] for row in lines])
    inv = n[:6, :].inv()
    e = (-n[6:, :]*inv).row_join(sp.eye(8))
    e *= sp.ilcm(*(z.q for z in e))
    assert e*n == sp.zeros(8, 6)
    vec = [tuple(map(int, e*sp.Matrix([int(j in line) for line in lines])))
           for j in range(36)]

    def half(blocks):
        options = [seq[side::2] for seq in blocks for side in (0, 1)]
        for cells in product(*options):
            yield sum(1 << j for j in cells), tuple(map(sum, zip(*(vec[j] for j in cells))))

    # A single mask has one occurrence in each of 12 triples.
    seen = defaultdict(list)
    second = list(half(h[3:]))
    for x, a in half(h[:3]):
        for y, b in second:
            sig = tuple(r+s for r, s in zip(a, b))
            scale = gcd(*sig)
            assert scale
            key = tuple(r//scale for r in sig)
            mask = x | y
            for prev, d in seen[key]:
                if mask & prev:
                    continue
                assert d == scale
                labels = [0 if mask >> j & 1 else 2 if prev >> j & 1 else 1
                          for j in range(36)]
                q = sp.Matrix([6-sum(labels[j] for j in line) for line in lines])
                w = inv*q[:6, :]
                assert n*w == q and all(z.is_integer for z in w)
                yield labels, [int(z-min(w)) for z in w]
            seen[key].append((mask, scale))


def differences(h, lines, labels):
    variables = [None]*36
    for i, seq in enumerate(h):
        for j, e in enumerate(seq):
            variables[e] = 2*i+j%2
    basis = []
    for color in range(3):
        m = sp.zeros(14, 12)
        for i, line in enumerate(lines):
            for e in line:
                if labels[e] == color:
                    m[i, variables[e]] += 1
        # Column 6 redundant once all rows and five columns balance.
        basis.append(sp.Matrix.vstack(*(m[i, :]-m[0, :] for i in range(1, 14)
                                        if i != 11)))
    return basis


def determinant(m):
    return DomainMatrix.from_Matrix(m).det().as_expr()


def certify(expr):
    # Both f(1+x) and (1+x)^deg f * f(1/(1+x)) have a definite sign.
    f = sp.Poly(expr, T, domain=sp.ZZ)
    assert not f.is_zero
    reflected = sp.Poly.from_list(f.all_coeffs()[::-1], gens=T, domain=sp.ZZ)
    for p in (f, reflected):
        v = p.shift(1).all_coeffs()
        assert min(v) >= 0 or max(v) <= 0


def special(m):
    # Two free variables on ten rows. Check the five pair differences.
    ref = m.subs(T, 3)
    rows0 = ref.T.rref()[1]
    cols = ref.rref()[1]
    assert len(cols) == 10
    free = [i for i in range(12) if i not in cols]
    n = m.extract(rows0, cols)
    den = determinant(n)
    certify(den)
    u = sp.zeros(12, 2)
    for j, index in enumerate(free):
        u[index, j] = den
        for k, i in enumerate(cols):
            e = n.copy()
            e[:, k] = -m.extract(rows0, [index])
            u[i, j] = determinant(e)
    v = []
    for i in range(0, 12, 2):
        p, q = u[i, :]
        r, s = u[i+1, :]
        v.append(sp.Matrix([[p*r, p*s+q*r, q*s]]))
    diff = sp.Matrix.vstack(*(line-v[0] for line in v[1:])).applyfunc(sp.expand)
    pivots = diff.subs(T, 3).T.rref()[1]
    assert len(pivots) == 3
    g = determinant(diff.extract(pivots, range(3)))
    certify(g)
    return 'quadratic'


def sample(m):
    # Fraction-free elimination with a fixed right side.
    a = [list(row)+[2**i+1] for i, row in enumerate(m)]
    n = len(a)
    sign = previous = 1
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        if k != i:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        p = a[i][i]
        for j in range(i+1, n):
            u = a[j][i]
            for l in range(i+1, n+1):
                a[j][l], rem = divmod(p*a[j][l]-u*a[i][l], previous)
                assert rem == 0
        previous = p
    d = sign*previous
    y = [0]*n
    for i in reversed(range(n)):
        y[i] = (d*a[i][n]-sum(a[i][j]*y[j] for j in range(i+1, n)))//a[i][i]
    assert all(sum(b*c for b, c in zip(row, y)) == d*(2**i+1)
               for i, row in enumerate(m))
    return [d]+y


def interpolate(values):
    # Newton forward differences on 2..26, scaled uniformly by 24!.
    v = list(values)
    assert len(v) == 25
    out = [0]*25
    term = [1]
    for i in range(25):
        c = v[0]*(factorial(24)//factorial(i))
        for j, u in enumerate(term):
            out[j] += c*u
        v = [b-a for a, b in zip(v, v[1:])]
        term = [b-(2+i)*a for a, b in zip(term+[0], [0]+term)]
    return sp.Poly.from_list(out[::-1], gens=T, domain=sp.ZZ)


def regular(basis, exponents):
    a, b, c = ([list(map(int, row)) for row in mat.tolist()] for mat in basis)

    def at(t):
        return [[x+t*y+t*t*z for x, y, z in zip(*row)] for row in zip(a, b, c)]

    data = [sample(at(t)) for t in range(2, 27)]
    f, *v = map(interpolate, zip(*data))
    assert not f.is_zero and all(p.degree() <= 22 for p in v)
    powers = [sp.Poly(T**k, T) for k in exponents]
    # At a solution, the adjugate times any vector is either zero
    # or proportional to the twelve unknowns.
    for i in range(1, 6):
        r = powers[0]*v[2*i]*v[2*i+1]-powers[i]*v[0]*v[1]
        f = f.gcd(r)
    for k in (0, 1):
        while f.eval(k) == 0:
            f = f.exquo(sp.Poly(T-k, T))
    assert not f.count_roots(0, sp.oo)


def check():
    counts = Counter()
    assert len(list(heads())) == 4
    for h, p in layouts():
        counts['layouts'] += 1
        lines = rows(p)
        total = 0
        for t, exponents in pairs(h, lines):
            total += 1
            basis = differences(h, lines, t)
            if not any(exponents):
                a, b, c = basis
                m = a+T*b+T**2*c
                if not determinant(m):
                    counts[special(m)] += 1
                    continue
            regular(basis, exponents)
            counts['regular'] += 1
        assert total == 374
        print(counts, flush=True)
    assert counts == dict(layouts=6, regular=2238, quadratic=6)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check()
