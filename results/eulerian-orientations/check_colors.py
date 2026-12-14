"""Check the finite tensor identities in COLORS.md by integer enumeration."""
from itertools import combinations, product


def odd_product(n):
    result = 1
    for i in range(1, n, 2):
        result *= i
    return result


def local_states(d):
    for bits in product(range(2), repeat=d):
        red = sum(bits)
        if red % 2 == 0:
            weight = odd_product(red)*odd_product(d - red)
            yield bits, weight, d - 2*red, red*(d - red)//2


def verify(d, ends):
    r = d//2
    n = max(ends) + 1
    assert len(ends) == d*n and all(ends.count(i) == d for i in range(n))
    # Convert a sequence of edge endpoints into the indices of the ports.
    ports = [(v, ends[:i].count(v)) for i, v in enumerate(ends)]
    pairs = list(zip(ports[::2], ports[1::2]))
    diagonal, rotated = [0]*4, [0]*4
    count = 0
    for states in product(local_states(d), repeat=n):
        weight, signed, mixed = 1, 0, 0
        for _, w, a, b in states:
            weight *= w
            signed += a
            mixed += b
        # D = diag(2,1/2), B = [[5,3],[3,5]]/4. Clear 4 per edge.
        x, y = weight, weight
        for (u, i), (v, j) in pairs:
            a, b = states[u][0][i], states[v][0][j]
            x *= 0 if a != b else (2 if a else 8)
            y *= 3 if a != b else 5
        for stats, value in [(diagonal, x), (rotated, y)]:
            stats[0] += value
            stats[1] += signed*value
            stats[2] += signed**2*value
            stats[3] += mixed*value
        count += 1
    assert diagonal[0] == rotated[0] > 0
    assert rotated[1] == 0
    assert 2*(diagonal[3]+rotated[3]) == r*(r-1)*n*rotated[0]
    # coth(log 2) = 5/3. The sign sum, prior to division by dn, is signed.
    assert 3*rotated[2] == 10*diagonal[1]
    return count


if __name__ == "__main__":
    cases = [(4, [0]*4), (4, [0,1]*4), (4, [0,0,0,1,0,1,1,1]),
             (4, [0,1,1,2,2,0]*2), (4, [0,1,1,2,2,3,3,0]*2),
             (4, [x for e in combinations(range(5),2) for x in e]),
             (6, [0,1,1,2,2,0]*3), (6, [0]*6+[1]*6),
             (8, [0,1]*8), (10, [0]*10)]
    print(len(cases), "graphs,", sum(verify(d, g) for d, g in cases),
          "locally even port assignments")
