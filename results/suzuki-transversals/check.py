"""Finite checks of the Suzuki coordinates, graph blocks and transversal bound."""
from itertools import combinations, product


def check(m, modulus):
    q = 2**(2*m+1)
    theta = 2**(m+1)
    F = range(q)

    def mul(x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            x <<= 1
            if x & q:
                x ^= modulus
            y >>= 1
        return result

    table = [[mul(x, y) for y in F] for x in F]
    assert all(len(set(table[h])) == q for h in F if h)

    def power(x, n):
        a = 1
        for _ in range(n):
            a = table[a][x]
        return a

    T = [power(x, theta) for x in F]
    f = [table[x][T[x]] for x in F]
    assert sorted(f) == list(F)

    def norm(x, y):
        return table[x][f[x]] ^ table[x][y] ^ T[y]

    def root(a, b):
        return ((1, 0, 0, 0), (norm(a, b), 1, b, a),
                (a, 0, 1, 0), (f[a] ^ b, 0, T[a], 1))

    def act(row, matrix):
        def dot(column):
            r = 0
            for u, v in zip(row, column):
                r ^= table[u][v]
            return r
        return tuple(map(dot, zip(*matrix)))

    def swap(row):
        x, y, z, w = row
        return y, x, w, z

    for i in range(4):
        row = tuple(int(i == j) for j in range(4))
        r = act(row, root(0, 1))
        r = swap(act(swap(r), root(1, 1)))
        assert act(r, root(1, 0)) == swap(row)

    zero = (0, 0)
    pairs = list(product(F, repeat=2))
    J = {None: zero, zero: None}
    for x, y in pairs[1:]:
        scale = norm(x, y)
        assert scale
        inverse = table[scale].index(1)
        a, b = table[y][inverse], table[x][inverse]
        assert norm(a, b) == inverse
        J[x, y] = (a, b)
    assert all(J[J[z]] == z for z in J)

    def move_to_zero(z, p):
        if p is None:
            return None
        a, b = z
        x, y = p
        return x ^ a, y ^ b ^ f[a] ^ table[T[a]][x]

    if q == 8:
        for a, b in pairs:
            matrix = root(a, b)
            for x, y in pairs:
                u, v = a ^ x, b ^ y ^ table[T[a]][x]
                assert act((norm(x, y), 1, y, x), matrix) == (norm(u, v), 1, v, u)
        total = 0
        for x, y, z in combinations([None] + pairs, 3):
            if x is not None:
                y, z = J[move_to_zero(x, y)], J[move_to_zero(x, z)]
            z = move_to_zero(y, z)
            if z[0] == 0:
                z = J[z]
            assert z[0]
            total += 1
        print("Normalized triples", total)

    # Every nonzero binary linear form on the second coordinate.
    blocks = 0
    for mask in F[1:]:
        sign = [(-1)**bin(mask & y).count("1") for y in F]
        r = next(x for x in F if sign[f[x]] == -1)
        phase = [sign[table[T[r]][x]] for x in F]
        assert all(phase[x]*phase[x ^ r] == -1 for x in F)
        for c in F:
            M = [[0]*q for _ in F]
            for x in F:
                for t in F[1:]:
                    s = table[T[x]][t] ^ table[c][f[t]]
                    M[x][x ^ t] = sign[s] + sign[s ^ f[t]]
            assert all(M[x][y] == M[y][x] for x in F for y in F)
            assert all(phase[x]*M[x ^ r][y] == M[x][y ^ r]*phase[y ^ r]
                       for x in F for y in F)
            assert sum(a*a for row in M for a in row) == 2*q*(q-2)
            blocks += 1
    assert q*(q-2) < (q-1)**2
    print("q =", q, "blocks =", blocks, "squared norm bound =", q*(q-2))


if __name__ == "__main__":
    check(1, 0b1011)
    check(2, 0b100101)
