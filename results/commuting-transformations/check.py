"""Independent finite checks. Use ordinary composition and labeled finite sets."""

from itertools import combinations, permutations, product


def compose(f, g):
    return tuple(f[i] for i in g)


def star(n, z):
    return frozenset(product(*[(z,) if x == z else (x, z) for x in range(n)]))


def graph(maps):
    """Bit i in neighbors[j] iff maps i and j are distinct and commute."""
    if not maps:
        return []
    n = len(maps[0])
    masks = [[0] * n for _ in range(n)]
    for j, g in enumerate(maps):
        for x, y in enumerate(g):
            masks[x][y] |= 1 << j
    result = []
    for j, f in enumerate(maps):
        possible = ((1 << len(maps)) - 1) ^ (1 << j)
        for x in range(n):
            matching = 0
            for y in range(n):
                # g(x) = y and g(f(x)) = f(y)
                matching |= masks[x][y] & masks[f[x]][f[y]]
            possible &= matching
        result.append(possible)
    return result


def at_least(maps, size):
    """Enumerate cliques of the desired size, failing on any larger clique."""
    adj = graph(maps)

    def visit(chosen, pool):
        need = size - len(chosen)
        if not need:
            assert not pool, "strictly larger clique"
            yield frozenset(chosen)
            return
        if pool.bit_length() < need:
            return
        # Greedily color the pool by removing independent sets.
        todo, order, colors = pool, [], 0
        while todo:
            colors += 1
            available = todo
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                order.append((i, colors))
                todo ^= bit
                available = (available ^ bit) & ~adj[i]
        # Each prefix can use only the colors assigned up to its endpoint.
        for i, upper in reversed(order):
            if upper < need:
                return
            pool ^= 1 << i
            yield from visit(chosen + [maps[i]], pool & adj[i])

    return set(visit([], (1 << len(maps)) - 1))


def small(n):
    points = tuple(range(n))
    maps = list(product(points, repeat=n))
    goal = {star(n, z) for z in points}
    if n == 2:
        goal.add(frozenset(permutations(points)))
    noncentral = [f for f in maps if f != points]
    size = 2 ** (n - 1)
    if n <= 5:
        found = {s | {points} for s in at_least(noncentral, size - 1)}
        assert found == goal
    else:
        # Every nonempty clique contains a vertex conjugate to a representative.
        seen = set()
        reps = 0
        for f in noncentral:
            if f in seen:
                continue
            reps += 1
            for p in permutations(points):
                inv = tuple(p.index(i) for i in points)
                seen.add(compose(p, compose(f, inv)))
            link = [g for g in noncentral if g != f and compose(f, g) == compose(g, f)]
            found = {s | {points, f} for s in at_least(link, size - 2)}
            assert found == {s for s in goal if f in s}
        assert seen == set(noncentral)
        print(f"T_{n} nonidentity conjugacy classes: {reps}")
    print(f"T_{n} maximum {size}, {len(goal)} families")
    # Partial maps on n-1 points, with n-1 representing the undefined value.
    if n >= 2:
        z = n - 1
        empty = (z,) * n
        vertices = [f for f in noncentral if f[z] == z and f != empty]
        assert at_least(vertices, size - 2) == {star(n, z) - {points, empty}}
        print(f"P_{n-1} maximum {size}, unique family")


def numbers(limit):
    xi = [0] + [max(r ** (n - r) for r in range(1, n + 1)) for n in range(1, limit + 1)]
    assert xi[1:8] == [1, 1, 2, 4, 9, 27, 81]
    bound = [0] + [2 ** (n - 1) if n <= 6 else 1 + xi[n] for n in range(1, limit + 1)]
    for n in range(3, limit + 1):
        assert xi[n - 1] + 2 ** (n - 2) < bound[n]
        if n >= 7:
            assert xi[n] >= 3 * xi[n - 1] and xi[n] > 2 ** (n - 1)
        for k in range(2, n):
            split = bound[k] * bound[n + 1 - k]
            assert split <= bound[n] and (split == bound[n]) == (n <= 6)
    print(f"Integer inequalities through {limit}")


def first_large():
    points = tuple(range(7))
    count = 0
    for image in combinations(points, 3):
        for z in image:
            null = set(product(*[(z,) if x in image else image for x in points]))
            assert len(null) == 81 and points not in null
            assert all(compose(f, g) == (z,) * 7 for f in null for g in null)
            count += 1
    print(f"T_7 checked {count} constructions of size 82, no upper bound by search")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    numbers(150)
    first_large()
    for n in range(1, 7):
        small(n)
