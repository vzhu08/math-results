"""Reproduce the central game and the obstruction to fixed symmetric priorities."""
from collections import Counter
from itertools import product


def zone(p):
    x, y = map(abs, p)
    return 10 * max(x, y) + min(x, y)


HOLES = [p for p in product(range(-3, 4), repeat=2) if zone(p) % 10 <= 1]
CENTER = (0, 0)
START = set(HOLES) - {CENTER}
JUMPS = [(a, ((a[0]+c[0])//2, (a[1]+c[1])//2), c)
         for a, c in product(HOLES, repeat=2)
         if sorted(abs(x-y) for x, y in zip(a, c)) == [0, 2]]
ZONES = (31, 30, 21, 20, 11, 10, 0)
LINEAR = dict(zip(HOLES, (
    -2, 0, -1,
    -1, 2, 1,
    0, -2, -1, 2, -2, 1, 0,
    -1, -1, 2, 3, 1, 1, -1,
    -1, -1, -2, 0, 0, -1, -1,
    0, -2, 2,
    -3, 0, -2)))
SINGLE = dict(zip(ZONES, (-3, -4, 2, 2, 0, 0, 1)))
EDGE = {(31,30): -3, (31,21): 1, (30,20): 2, (21,20): -1,
        (21,11): 3, (20,10): 4, (11,10): -2, (10,0): 3}
PAIRS = [(a, b, EDGE[tuple(sorted((zone(a), zone(b)), reverse=True))])
         for a in HOLES for b in HOLES if a < b
         and sum(abs(x-y) for x, y in zip(a, b)) == 1]


def linear(s):
    return sum(LINEAR[p] for p in s)


def invariant(s):
    return sum(SINGLE[zone(p)] for p in s) + sum(
        w for a, b, w in PAIRS if a in s and b in s)


def play(score, strict):
    layer = {frozenset(START)}
    counts, choices = [], []
    while True:
        counts.append(len(layer))
        if layer == {frozenset({CENTER})}:
            break
        children = set()
        for s in layer:
            values = {(s - {a,b}) | {c}: score((s - {a,b}) | {c})
                      for a,b,c in JUMPS if a in s and b in s and c not in s}
            assert values
            best = max(values.values())
            top = {t for t,v in values.items() if v == best}
            if strict:
                assert len(top) == 1
            children.update(top)
            choices.append(len(values))
        layer = children
    assert len(counts) == 32
    assert (sum(counts), sum(choices)) == ((32, 227) if strict else (226, 1576))
    print(score.__name__, counts, 'visited', sum(counts), 'successors', sum(choices))


def orbit(jump):
    def act(p, u, v, swap):
        x, y = p[::-1] if swap else p
        return u*x, v*y
    return min(tuple(act(p,u,v,b) for p in jump)
               for u,v,b in product((-1,1), (-1,1), (False,True)))


def priority():
    types = sorted(set(map(orbit, JUMPS)))
    assert len(types) == 12
    masks = []
    for jump in JUMPS:
        a,b,c = [1 << HOLES.index(p) for p in jump]
        masks.append((a+b, c, types.index(orbit(jump))))
    terminal = Counter()
    nodes = 0

    def visit(s, blocked, pegs):
        nonlocal nodes
        nodes += 1
        options = {}
        for take, put, i in masks:
            if s & take == take and not s & put:
                options.setdefault(i, s ^ (take + put))
        if not options:
            terminal[pegs] += 1
            assert pegs > 1
            return
        active = sum(1 << i for i in options)
        # A type beaten earlier cannot outrank an active type that beat it.
        # Direct constraints suffice. Cyclic branches can only add extra tests.
        for i, t in options.items():
            if blocked[i] & active:
                continue
            child = list(blocked)
            for j in options:
                if i != j:
                    child[j] |= 1 << i
            visit(t, child, pegs-1)
    visit((1 << 33) - 1 - (1 << HOLES.index(CENTER)), [0]*12, 32)
    assert (nodes, sum(terminal.values()), min(terminal)) == (1101604, 176125, 2)
    print('nodes', nodes, 'no-jump leaves', sum(terminal.values()), sorted(terminal.items()))


if __name__ == '__main__':
    assert len(HOLES) == 33 and len(JUMPS) == 76 and len(PAIRS) == 52
    assert all(b in HOLES for a,b,c in JUMPS)
    play(linear, True)
    play(invariant, False)
    priority()
