"""Exact projection tests with changing input neighborhoods, no floating point."""
from fractions import Fraction as F
from random import Random


def mean(values):
    t = list(values)
    return F(sum(t), len(t))


def square_projection(values, mask):
    sums = {}
    for x, f in enumerate(values):
        key = x & mask
        sums[key] = sums.get(key, 0) + f
    return sum(b*b for b in sums.values()) * F(len(sums), len(values)**2)


def run(seed):
    rng = Random(seed)
    n, m = 7, 6
    users = [rng.sample(range(m), 3) for j in range(n)]
    support = [sum(1 << j for j in range(n) if i in users[j]) for i in range(m)]
    tables = [{x & s: rng.randrange(4) == 0 for x in range(1 << n)} for s in support]
    vals = [[int(t[x & s]) for x in range(1 << n)] for t, s in zip(tables, support)]
    k = max(map(len, users))
    trials = dynamic = 0
    for z in [F(0), F(1, 2), F(3, 4)]:
        W = [z**sum(a) for a in zip(*vals)]
        for u in range(1 << n):
            assert square_projection(W, u)-mean(W)**2 <= (
                2**k * sum(square_projection(f, u) for f in vals))
            trials += 1

    for bits in range(1, n):
        Y = range(1 << (n-bits))
        masks = set()
        for x in range(1 << bits):
            g = [[f[x | (y << bits)] for y in Y] for f in vals]
            q = list(map(mean, g))
            A = [i for i, v in enumerate(q) if v >= F(1, 2)]
            C = [i for i, v in enumerate(q) if v <= F(1, 4)]
            U = sum(1 << (j-bits) for j in range(bits, n) if set(users[j]) & set(A))
            masks.add(U)
            variance = sum(square_projection(g[i], U)-q[i]**2 for i in C)
            charges = [F(0) for i in range(m)]
            for i in C:
                for t in range(1, len(Y)):
                    coeff = mean(g[i][y] * (-1)**bin(t & y).count("1") for y in Y)
                    first = bits + (t & -t).bit_length()-1
                    for j in users[first]:
                        charges[j] += coeff**2
            assert variance <= sum(charges[j] for j in A)
            assert sum(charges) <= k * sum(q[i] for i in C)
            trials += 1
        dynamic += int(len(masks) > 1)
    return trials, dynamic


if __name__ == "__main__":
    print("tests, changing neighborhoods",
          tuple(map(sum, zip(*(run(seed) for seed in range(24))))))
