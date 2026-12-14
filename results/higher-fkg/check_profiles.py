"""Check a separating law on a cube of ternary profiles. Python 3.12 and NumPy."""

import os
from itertools import permutations, product
from math import comb

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

S = list(product(range(3), repeat=3))
P = list(permutations(range(3)))
DATA = { (0, 0, 26): 1, (0, 4, 26): 6, (0, 5, 21): 3,
         (0, 8, 23): 12, (1, 1, 26): 4, (1, 2, 25): 8,
         (1, 4, 20): 16, (2, 12, 12): 3, (4, 20, 24): 6 }


def increasing(prefix=()):
    i = len(prefix)
    if i == len(S):
        yield prefix
    else:
        if all(not prefix[j] or not all(x <= y for x, y in zip(S[j], S[i]))
               for j in range(i)):
            yield from increasing(prefix+(0,))
        yield from increasing(prefix+(1,))


def law():
    m = np.zeros((27, 27, 27), dtype=np.int64)
    for (a, b, c), k in DATA.items():
        for p in P:
            t = [sum((9, 3, 1)[i]*S[j][p[i]] for i in range(3))
                 for j in (a, b, c)]
            for r in P:
                m[tuple(t[i] for i in r)] += k
    assert m.sum() == 59*36
    return m


def kernel(m):
    # H(f,g,h) = sum L[i,j,k] f[i] g[j] h[k].
    l = m.copy()
    a, b = np.indices((len(m), len(m)))
    for ids in ((a, a, b), (a, b, a), (b, a, a)):
        l[ids] -= m.sum(2)
    a = np.arange(len(m))
    l[a, a, a] += 2*m.sum((1, 2))
    return l


def check():
    m = law()
    j = np.flatnonzero(m.sum((1, 2)))
    v = np.array(list(increasing()), dtype=np.int64)
    assert len(v) == 980
    u = np.unique(v[:, j], axis=0)
    assert len(u) == 528
    m = m[np.ix_(j, j, j)]
    for k in range(len(m)):
        a = m[:, :, k]
        r = u @ (np.diag(a.sum(1))-a) @ u.T
        assert r.min() >= 0
    l = kernel(m)
    assert np.abs(l).sum() <= 6*m.sum()
    for i, a in enumerate(u):
        values = u[i:] @ np.tensordot(a, l, axes=(0, 0)) @ u[i:].T
        assert values.min() >= 0
    print(len(j), "profiles,", comb(len(u)+2, 3), "unordered triples")
    # One uniformly chosen row gets a fresh high bit.
    extra = np.zeros((8, 8, 8), dtype=np.int64)
    profiles = np.array(S)[j]
    for high in range(3):
        ids = [(profiles >= 2-int(high == i)) @ np.array([4, 2, 1])
               for i in range(3)]
        np.add.at(extra, np.ix_(*ids), m)
    bits = np.array(list(product(range(2), repeat=3))).T
    out = np.einsum('ijk,i,j,k', kernel(extra), *bits)
    print(int(out), "over", 3*int(m.sum()))
    assert out == -132


if __name__ == "__main__":
    check()
