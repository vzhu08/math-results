"""Independent finite checks for the binary propelinear constructions.

Coordinates are numbered from zero. A permutation p sends i to p[i].
Run with Python 3.7 or newer and assertions enabled.
"""
from itertools import combinations, product


def compose(p, q):
    return tuple(p[i] for i in q)


def action(p, v):
    return sum(1 << j for i, j in enumerate(p) if (v >> i) & 1)


def closure(n, generators):
    """Compute positive words in a finite group. Check injectivity on the fly."""
    identity = tuple(range(n))
    seen = {0: identity}
    todo = [0]
    while todo:
        x = todo.pop()
        for v, q in generators:
            y = x ^ action(seen[x], v)
            r = compose(seen[x], q)
            if y in seen:
                assert seen[y] == r
            else:
                seen[y] = r
                todo.append(y)
    return seen


def swapped(n, edges, bits):
    p = list(range(n))
    for i, (a, b) in enumerate(edges):
        if (bits >> i) & 1:
            p[a], p[b] = p[b], p[a]
    return tuple(p)


def regular_pair(n):
    ident = tuple(range(n))
    generators = [(1, (1, 2, 3, 0) + ident[4:]), (2, (2, 1, 0, 3) + ident[4:])]
    for i in range(4, n):
        j = i ^ 1
        generators.append((1 << i, swapped(n, [(i, j)], 1) if j < n else ident))
    first = closure(n, generators)
    edges = list(zip([2] + list(range(5, n, 2)), range(4, n, 2)))
    other = []
    for i in range(n):
        activated = [e for e in edges if i in e]
        if i == 3:
            activated.append((0, 1))
        other.append((1 << i, swapped(n, activated, 1)))
    second = closure(n, other)
    assert len(first) == len(second) == 2 ** n
    assert set(first.values()) & set(second.values()) == {ident}
    assert first.items() & second.items() == {(0, ident)}


def subspaces(n, k):
    spaces = {frozenset([0])}
    for _ in range(k):
        spaces = {u | frozenset(x ^ y for x in u)
                  for u in spaces for y in range(1, 1 << n) if y not in u}
    return spaces


def mul(x, y, k):
    # The irreducible polynomials z^2+z+1, z^3+z+1 and z^4+z+1.
    modulus = {2: 7, 3: 11, 4: 19}[k]
    value = 0
    while y:
        if y & 1:
            value ^= x
        y >>= 1
        x <<= 1
        if x >> k:
            x ^= modulus
    return value


def rank_maps(k, m, r):
    """Yield the tables of the transposed binary linearized maps."""
    for coefficients in product(range(1 << k), repeat=m - r + 1):
        if not any(coefficients):
            continue
        columns = []
        for j in range(m):
            z, value = 1 << j, 0
            for a in coefficients:
                value ^= mul(a, z, k)
                z = mul(z, z, k)
            columns.append(value)
        table = tuple(sum((bin(x & col).count("1") % 2) << j
                          for j, col in enumerate(columns)) for x in range(1 << k))
        assert table.count(0) <= 1 << (k - r)
        yield table


def rounds(n):
    # Delete the dummy point for odd n.
    h = n if n % 2 else n - 1
    for i in range(h):
        edges = [((i - j) % h, (i + j) % h) for j in range(1, (h + 1) // 2)]
        yield edges if n % 2 else edges + [(i, h)]


def extra_groups(n, k, r):
    # Test one k-space per matching with m = floor(n/2) = min(k,n-k).
    m = n // 2
    assert k == n - m
    for edges in rounds(n):
        fixed = [x for x in range(1 << n)
                 if action(swapped(n, edges, (1 << m) - 1), x) == x]
        assert len(fixed) == 1 << k
        assert all(fixed[i] ^ fixed[j] == fixed[i ^ j]
                   for i in range(1 << k) for j in range(1 << k))
        for table in rank_maps(k, m, r):
            group = {x: swapped(n, edges, table[i]) for i, x in enumerate(fixed)}
            assert group == closure(n, list(group.items()))
            yield group


def check_distance(a, b, cap):
    common = a.keys() & b.keys()
    agree = len(a.items() & b.items())
    delta = {compose(tuple(map(a[x].index, range(len(a[x])))), b[x]) for x in common}
    assert len(common) == agree * len(delta)
    assert agree <= cap


def check_augmentation(n, k, r):
    cap = 1 << (k - r)
    spaces = subspaces(n, k)
    ident = tuple(range(n))
    codes = list(extra_groups(n, k, r))
    expected = (n * (n - 1) // (2 * (n - k))) * (2 ** (k * (n - k - r + 1)) - 1)
    assert len(codes) == expected
    for space in spaces:
        t = dict.fromkeys(space, ident)
        for c in codes:
            check_distance(c, t, cap)
    for a, b in combinations(codes, 2):
        check_distance(a, b, cap)
    count = len(codes) * len(spaces) + len(codes) * (len(codes) - 1) // 2
    print((n, 2 * r, k), len(spaces), "spaces,", len(codes), "extras,", count, "pairs")
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These checks require assertions.")
    for length in range(4, 13):
        regular_pair(length)
    print("Disjoint regular pairs verified for n = 4 through 12.")
    total = 0
    for k in range(2, 5):
        for m in range(1, k + 1):
            for r in range(1, m + 1):
                tables = set(rank_maps(k, m, r))
                assert len(tables) == 2 ** (k * (m - r + 1)) - 1
                total += len(tables)
    print(total, "nonzero rank maps checked.")
    cases = [(4, 2, 1), (4, 2, 2), (5, 3, 1), (5, 3, 2), (6, 3, 2), (6, 3, 3)]
    print(sum(check_augmentation(*case) for case in cases), "pairs checked.")
