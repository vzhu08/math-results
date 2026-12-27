"""Full opposite-line Smith replay for the four undecided examples."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from test_profiles import layout

SIGMA = 1
H = [[1 if bin(a & i).count("1") % 2 == 0 else -1 for i in range(64)]
     for a in range(64)]


@lru_cache(None)
def derivatives(labels):
    """Normalized derivatives over F2 from a Walsh group modulo 16."""
    columns = [H[a] for a in labels]
    out = []
    for modulus in (16, 8, 4, 2):
        while columns:
            # An odd pivot is a unit in the current residue ring.
            pivot = next(((j, i) for j, col in enumerate(columns)
                          for i, x in enumerate(col) if x & 1), None)
            if pivot is None:
                columns = [[x//2 for x in c] for c in columns]
                break
            j, i = pivot
            col = columns.pop(j)
            inv = next(w for w in range(1, modulus, 2) if col[i]*w % modulus == 1)
            for t, c in enumerate(columns):
                a = c[i]*inv % modulus
                if a:
                    columns[t] = [(x-a*y) % modulus for x, y in zip(c, col)]
            out.append(sum(((col[r] ^ col[r ^ SIGMA]) & 1) << (r//2)
                           for r in range(0, 64, 2)))
    return tuple(out)


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def groups(line):
    out = defaultdict(set)
    for shift, a in line:
        out[shift].add(a)
    return out


def crossing(row, col):
    spaces = defaultdict(list)
    for t in row.keys() | col.keys():
        labels = tuple(sorted(row.get(t, set()) | col.get(t, set())))
        spaces[t//2].extend(derivatives(labels))
    return sum(rank(s) for s in spaces.values())


def replay():
    for ru, cu in product((False, True), repeat=2):
        square = layout(ru, cu)
        rows = list(map(groups, square))
        cols = list(map(groups, zip(*square)))
        hist = Counter(crossing(r, c) for r in rows for c in cols)
        print(ru, cu, dict(hist), flush=True)
        assert hist == {14: 4096}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the replay.")
    replay()
