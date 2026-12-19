"""Exact hyperplane subdivision for Catch-Up on three adjacent pairs."""
from functools import lru_cache, reduce
from itertools import combinations, product
from math import gcd
from verify import margins


def primitive(ray):
    g = abs(reduce(gcd, ray, 0)) or 1
    return tuple(x // g for x in ray)


def dot(normal, point):
    return sum(a*x for a, x in zip(normal, point))


# Coordinates are (a,b,c,u). In the slice c=1 these are the four vertices
# of a >= u >= 0, b >= a+2u, c >= b+2u. Only the last has u > 0.
CORNERS = ((0, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (1, 3, 5, 1))
WALLS = ((1, 0, 0, -1), (0, 0, 0, 1), (-1, 1, 0, -2), (0, -1, 1, -2))


def score_planes():
    planes = set()
    for i, j, k, l, m, n in product((-1, 0, 1), repeat=6):
        f = primitive((i+j, k+l, m+n, j+l+n-1))
        signs = [dot(f, v) for v in CORNERS]
        if min(signs) < 0 < max(signs):
            planes.add(min(f, tuple(-x for x in f)))
    return sorted(planes)


def split(cells, f, walls):
    at = lru_cache(None)(lambda x: dot(f, x))

    @lru_cache(None)
    def active(x):
        return {i for i, wall in enumerate(walls) if dot(wall, x) == 0}

    for cell in cells:
        pos = [x for x in cell if at(x) > 0]
        neg = [x for x in cell if at(x) < 0]
        if not pos or not neg:
            yield cell
            continue
        section = [x for x in cell if at(x) == 0]
        for x, y in product(pos, neg):
            common = active(x) & active(y)
            # The smallest face containing x,y is their edge precisely
            # when no other vertex lies on all these supporting planes.
            if any(common <= active(z) for z in cell if z != x and z != y):
                continue
            v = primitive(tuple(at(x)*b - at(y)*a for a, b in zip(x, y)))
            section.append(v)
        assert section and len(set(section)) == len(section)
        yield tuple(pos + section)
        yield tuple(neg + section)
        yield tuple(section)


def check_three():
    cells = [tuple(c) + (CORNERS[-1],)
             for size in range(4) for c in combinations(CORNERS[:3], size)]
    planes = score_planes()
    for i, f in enumerate(planes):
        cells = list(split(cells, f, WALLS + tuple(planes[:i])))
    print('Three pairs, cutting planes', len(planes), 'cells', len(cells), flush=True)
    for cell in cells:
        a, b, c, u = primitive(tuple(map(sum, zip(*cell))))
        assert 0 < u <= a and a+2*u <= b and b+2*u <= c
        coins = (a, a+u, b, b+u, c, c+u)
        result, = margins(coins, [u])
        assert result == 0, (a, b, c, u, result)
        # Also check the prescribed upper-member opening at
        # the representative. The proof treats every point of each cell.
        if 2*c <= 2*a + b:
            x = c
        elif 2*b - a < c <= 2*a - 2*u:
            x = b
        else:
            x = a
        child = tuple(y for y in coins if y != x + u)
        assert margins(child, [x]) == [0], (a, b, c, u, x)
    print('All three-pair cells draw.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions to run the checks.')
    check_three()
