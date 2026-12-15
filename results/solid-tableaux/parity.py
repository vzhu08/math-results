"""Find a binary representation, then verify the defining recurrence globally."""
from itertools import product
from collections import deque, defaultdict
import numpy as np


DIGITS = list(product(range(2), repeat=4))


def sample(n):
    data = np.zeros((n, n, n, (n + 7) // 8), dtype="uint8")
    data[0, 1, 0, 0] = data[0, 0, 1, 0] = 2
    for i in range(1, n):
        k = min(i + 2, n)
        p = (k + 7) // 8
        a = np.unpackbits(data[i - 1, :k, :k, :p], axis=2, bitorder="little")
        a = a[:, :, :k].copy()
        j = 1
        while j < k:
            b = a.copy()
            for r in range(3):
                b.swapaxes(r, 0)[j:] ^= a.swapaxes(r, 0)[:-j]
            a = b
            j *= 2
        data[i, :k, :k, :p] = np.packbits(a, axis=2, bitorder="little")
    return data


def fit(data, size):
    # Trial sections on a small box. We subsequently prove all identities.
    basis, vectors = {}, []

    def add(stride, off):
        extent = stride * size
        assert extent <= len(data)
        a = data[tuple(slice(x, extent, stride) for x in off[:3])]
        l = np.arange(off[-1], extent, stride)
        values = (a[:, :, :, l // 8] >> (l % 8)) & 1
        v = int.from_bytes(np.packbits(values).tobytes(), "little")
        coeff = 0
        while v:
            pivot = v.bit_length() - 1
            if pivot not in basis:
                key = 1 << len(vectors)
                vectors.append((stride, off))
                basis[pivot] = v, coeff ^ key
                return key
            w, mask = basis[pivot]
            v ^= w
            coeff ^= mask
        return coeff

    assert add(1, DIGITS[0]) == 1
    mats = {d: [] for d in DIGITS}
    for stride, off in vectors:
        for d in DIGITS:
            s = tuple(i + stride * j for i, j in zip(off, d))
            mats[d].append(add(2 * stride, s))
    base = sum(((int(data[x, y, z, w // 8]) >> (w % 8)) & 1) << i
               for i, (_, (x, y, z, w)) in enumerate(vectors))
    return base, mats


def dot(mask, vec):
    return (mask & vec).bit_count() % 2


def times(row, mat):
    res = 0
    while row:
        bit = row & -row
        res ^= mat[bit.bit_length() - 1]
        row ^= bit
    return res


def span_check(seed, origin, successors):
    # Each discrete state has a vector space of reachable row tuples.
    todo = deque([seed])
    bases = defaultdict(dict)
    while todo:
        state, v = todo.popleft()
        rows = bases[state]
        while any(v):
            i = next(i for i, x in enumerate(v) if x)
            pivot = (i, v[i].bit_length())
            if pivot not in rows:
                assert origin(state, v) == 0, (state, v)
                rows[pivot] = v
                todo.extend(successors(state, v))
                break
            v = tuple(a ^ b for a, b in zip(v, rows[pivot]))
    return sum(map(len, bases.values()))


def verify_counts(base, mats):
    assert all(dot(r, base) == ((base >> i) & 1)
               for i, r in enumerate(mats[DIGITS[0]]))
    # Row 0 evaluates D(u), row 1 the gated D(u), then four gated
    # predecessors. The remaining 3 bits represent ungated point masses
    # at (0,1,0,1), (0,0,1,1) and zero, respectively.
    def origin(q, v):
        return dot(v[0], base) ^ (int(min(q) >= 0) * dot(v[1], base)) ^ (v[6] >> 2)

    def successors(q, v):
        for d in DIGITS:
            nxt = tuple((i + d[0] - k) // 2 for i, k in zip(q, d[1:]))
            w = [times(v[0], mats[d]), times(v[1], mats[d]), 0, 0, 0, 0]
            for j in range(4):
                e = list(d)
                e[j] ^= 1
                w[1 if d[j] else j + 2] ^= times(v[j + 2], mats[tuple(e)])
            masses = [(0, 1, 0, 1), (0, 0, 1, 1), DIGITS[0]]
            w.append(4 * int(d in masses and (v[6] >> masses.index(d)) & 1))
            yield nxt, tuple(w)

    return span_check(((1, 1, 1), (1, 0, 1, 1, 1, 1, 3)), origin, successors)


def verify_diagonal(base, mats):
    # State gives the four offsets, the carry in 3n+3 and the number
    # of one bits already emitted, saturated at three.
    def origin(state, v):
        offsets, carry, weight = state
        ans = dot(times(v[0], mats[offsets]), base)
        return ans ^ (v[1] * int(weight + carry.bit_count() == 2))

    def successors(state, v):
        offsets, carry, weight = state
        for bit in range(2):
            d = tuple(j ^ bit for j in offsets)
            nxt = tuple((j + bit) // 2 for j in offsets)
            c = carry + 3 * bit
            yield (nxt, c // 2, min(3, weight + c % 2)), (times(v[0], mats[d]), v[1])

    return span_check((((0, 1, 0, 1), 3, 0), (1, 1)), origin, successors)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    start, matrices = fit(sample(192), 6)
    print("states", len(matrices[DIGITS[0]]))
    print("count identities", verify_counts(start, matrices))
    print("diagonal identities", verify_diagonal(start, matrices))
