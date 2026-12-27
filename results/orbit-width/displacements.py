"""Exact checks for displacement counts in elementary abelian groups."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd

from orbit_examples import abelian_tables


def span(spaces, add):
    support = {0}
    for H in spaces:
        support = {add[x][v] for x in support for v in H}
    return support


def interval(spaces, labels, add, sub, p):
    """Enumerate every displacement fiber and test the exceptional-step estimate."""
    assert sum(Fraction(1, len(H)) for H in spaces[:-1]) < Fraction(1, 2)
    G = range(len(add))
    exc = [i for i, H in enumerate(spaces)
           if not H <= span(spaces[i+1:], add)]
    fibers = defaultdict(list)
    for moves in product(*spaces):
        x, path = 0, []
        for v in moves:
            x = add[x][v]
            path.append(x)
        fibers[x].append(path)
    assert p**len(exc) <= len(fibers)
    dim = 0
    while p**dim < len(fibers):
        dim += 1
    assert p**dim == len(fibers)
    maximum = 0
    for u, paths in fibers.items():
        blocked = set(G)
        for path in paths:
            blocked.intersection_update(sub[0][add[z][v]]
                                        for z, v in zip(labels, path))
        for i, H in enumerate(spaces):
            counts = Counter(path[i] for path in paths)
            if i not in exc:
                assert all(counts[x] == counts[add[x][v]] for x in G for v in H)
                assert max(counts.values()) * len(H) <= len(paths)
        removed = {sub[0][add[labels[-1]][u]]} if len(spaces[-1]) == 1 else set()
        for x in blocked - removed:
            hits = sum(add[x][add[labels[i]][path[i]]] == 0
                       for i in exc for path in paths)
            assert 2 * hits > len(paths)
        assert len(blocked) <= max(1, 2*dim)
        maximum = max(maximum, len(blocked))
    return len(fibers), maximum


def prefix(spaces, add):
    """Check two-sided compensation conditional on both outputs."""
    middle = len(spaces) // 2
    H = spaces[middle]
    assert H <= span(spaces[:middle], add) and H <= span(spaces[middle+1:], add)
    counts = defaultdict(Counter)
    for moves in product(*spaces):
        x = 0
        for i, v in enumerate(moves):
            if i == middle:
                before = x
            x = add[x][v]
        counts[x, moves[middle]][before] += 1
    for tab in counts.values():
        assert all(tab[z] == tab[add[z][v]] for z in range(len(add)) for v in H)
    return len(counts)


def constants():
    def c(r):
        return 384 * (1 - Fraction(32, r+64))

    for r in range(160):
        assert c(r) >= max(1, 2*r)
    for r in range(160, 4097):
        t, s = 2**(r//2), 5*r//8
        assert t >= 2*r**3 and (4*r**2)**8 <= 2**r
        assert (8*r**5)**16 <= 800**16 * 2**(3*r)
        step = t // r**3
        assert (t+step-1)//step <= 2*r**3
        assert 2*r*r*t <= 2**s
        assert 4*r**5 * 2**(s//2) <= 800*t
        assert r*c(s)+804 <= (r-1)*c(r)
        assert 64*r*t <= 2**r
    # Fixed-p count in the gcd sum, including b = 1.
    for p in (2, 3, 5, 7):
        for s in range(6):
            b = p**s
            assert (p+1)*sum(b//gcd(j, b) for j in range(b)) == p*b*b+1


def run(p, rank):
    add, sub, generators, _ = abelian_tables(p, (1,)*rank)
    G = set(range(len(add)))
    lines = [{i for i in G if i % p == 0}, set(range(p))]
    if rank == 3:
        lines.append({0, generators[-1]})
    options = [{0}, G] + lines
    tests = fibers = maximum = shifts = 0
    for n in range(1, 4):
        for spaces in product(options, repeat=n):
            if sum(Fraction(1, len(H)) for H in spaces[:-1]) >= Fraction(1, 2):
                continue
            for suffix in product(G, repeat=n-1):  # remove common label shift
                count, top = interval(spaces, (0,)+suffix, add, sub, p)
                tests += 1
                fibers += count
                maximum = max(maximum, top)
    for H in lines + [G]:
        shifts += prefix([G, H, G], add)
        shifts += prefix([lines[0], lines[1], H, lines[1], lines[0]], add)
    # An absent compensator can force a deterministic prefix even for full H.
    for triple in [({0}, G, G), (G, G, {0})]:
        conditional = Counter(x for x, y, z in product(*triple)
                              if y == 0 and add[x][add[y][z]] == 0)
        assert conditional == {0: 1} and len(G) > 1
    print("p, rank", p, rank, "intervals", tests, "fibers", fibers,
          "maximum blocked", maximum, "conditional fibers", shifts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    for case in [(2, 2), (2, 3), (3, 2)]:
        run(*case)
