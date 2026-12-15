"""Checks for the restricted CNF separation theorem. Python 3.8+, stdlib."""

from collections import defaultdict
from itertools import product
from math import comb
from random import Random


def order(x, y):
    """First unequal coefficient at 1 of two position polynomials."""
    assert len(x) == len(y) and x != y
    return next(j for j in range(len(x)) if sum(
        (int(a) - int(b)) * comb(i, j)
        for i, (a, b) in enumerate(zip(x, y)) if i >= j))


def separator(x, y):
    n = len(x)
    t = order(x, y)
    d, r, delta = next(
        (d, r, k) for d in range(1, n + 1) for r in range(d)
        for k in [x[r::d].count('1') - y[r::d].count('1')] if k)
    q = next(p for p in range(2, n + 2) if delta % p)
    assert d <= 4 * (t + 1) * n.bit_length() and q <= 4 * n.bit_length()
    last = r + ((n - r - 1) // d) * d
    h = x[r:last:d].count('1') % q
    rules = []

    def new(*alternatives):
        rules.append(set(alternatives))
        return len(rules) - 1

    def join(*sequence):
        z = None
        for item in sequence:
            if item is not None:
                z = item if z is None else new((z, item))
        return z

    def power(a, k):
        if k < 2:
            return a if k else None
        return join(power(join(a, a), k // 2), a if k % 2 else None)

    def positive(a):
        b = new(*rules[a])
        rules[b].add((b, b))
        return b

    wild = new('0', '1')
    tail = power(wild, d - 1)
    z, u = [join(new(bit), tail) for bit in '01']
    zs = positive(z)
    unit = new(*rules[u], (zs, u))
    skip = power(wild, r)
    final = join(new(x[last]), power(wild, n - last - 1))
    residue = power(unit, h)
    batches = positive(power(unit, q))
    start = new()
    for a, b in product((None, batches), (None, zs)):
        rules[start].update(rules[join(skip, residue, a, b, final)])
    assert sum(map(len, rules)) <= 40 * (d.bit_length() + q.bit_length())
    return rules, start


def accepts(grammar, w):
    """Independent CYK recognizer, with no knowledge of d, r, h or q."""
    rules, start = grammar
    match = defaultdict(set)
    for i, row in enumerate(rules):
        for rhs in row:
            assert rhs in ('0', '1') or (
                isinstance(rhs, tuple) and len(rhs) == 2
                and all(a in range(len(rules)) and a != start for a in rhs))
            match[rhs].add(i)
    states = {}
    for j in range(1, len(w) + 1):
        states[j-1, j] = match[w[j-1]]
        for i in reversed(range(j - 1)):
            row = states[i, j] = set()
            for k in range(i + 1, j):
                for key in product(states[i, k], states[k, j]):
                    row.update(match.get(key, ()))
    return start in states[0, len(w)]


def check(x, y):
    g = separator(x, y)
    assert accepts(g, x) and not accepts(g, y)


def expand(a, b, recipe):
    return ''.join((a, b)[int(name)] for name in recipe)


def stage(a, b, u, v):
    """Taylor order of the determinant of the stage matrix, or None for zero."""
    def row(recipe):
        offsets = [[], []]
        pos = 0
        for ch in recipe:
            offsets[int(ch)].append(pos)
            pos += (a, b)[int(ch)]
        return offsets
    f, g = row(u)
    h, k = row(v)
    coeff = defaultdict(int)
    for i, j in product(f, k):
        coeff[i+j] += 1
    for i, j in product(g, h):
        coeff[i+j] -= 1
    for t in range(len(coeff)):
        if sum(c * comb(e, t) for e, c in coeff.items() if e >= t):
            return t
    return None


def run():
    count = 0
    for n in range(1, 7):
        words = [''.join(v) for v in product('01', repeat=n)]
        for x, y in product(words, repeat=2):
            if x != y:
                check(x, y)
                count += 1
    print(count, 'ordered pairs')
    rng = Random(131388)
    trials = 0
    while trials < 500:
        x, y = '0', '1'
        t = 0
        for _ in range(3):
            length = rng.randrange(2, 4)
            a, b = rng.sample([''.join(v) for v in product('01', repeat=length)], 2)
            x, y = expand(x, y, a), expand(x, y, b)
            t += order(a, b)
            assert order(x, y) == t
        check(x, y)
        trials += 1
    print(trials, 'three-stage substitutions')
    trials = 0
    while trials < 250:
        x, y = '0', '1'
        t = 1
        for _ in range(3):
            u, v = [''.join(rng.choices('01', k=rng.randint(1, 3)))
                    for _ in range(2)]
            dt = stage(len(x), len(y), u, v)
            x, y = expand(x, y, u), expand(x, y, v)
            if dt is None:
                assert x + y == y + x
                break
            t += dt
            assert order(x + y, y + x) == t
        else:
            check(x + y, y + x)
            trials += 1
    print(trials, 'nonuniform trials followed by a swap')


if __name__ == '__main__':
    run()
