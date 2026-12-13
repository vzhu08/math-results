"""Finite checks of the seven-letter paperfolding family. Python 3.9+."""
from itertools import product

TABLE = {
    (1, 1): (169, 169, 117, 32),
    (1, -1): (323, 271, 326, 326),
    (-1, 1): (169, 169, 271, 323),
    (-1, -1): (323, 271, 117, 23),
}


def fold(i, signs):
    level = 0
    while i % 2:
        i //= 2
        level += 1
    return signs[level % len(signs)] * (1 - i % 4)


def verify_table():
    for (s, l), block in TABLE.items():
        for j in range(2):
            e = (-1) ** j
            v, w = block[2*j:2*j+2]
            b, c = l - j*s, l + 2*j*s
            assert (v - e*(4 + 44*b)) % 121 == 0
            assert (w - 4*e*c) % 11 == 0
            assert (w - e*(4 + 3*b)) % 9 == 0
            assert (v - e*b) % 3 == 0
    for sign in (-1, 1):
        for x, y in product(range(11), repeat=2):
            if x or y:
                assert (sign*2*(x*x + y*y) - 12*x*y) % 11


def test(signs, shifts=128, orders=48):
    values = [x for r in range((shifts+2*orders+3)//4)
              for x in TABLE[(-1)**r, fold(r+1, signs)]]
    # Desnanot-Jacobi on exact integer determinants with consecutive shifts.
    prev, curr = [1]*(len(values)+2), values
    count = 0
    for n in range(1, orders+1):
        assert len(curr) >= shifts
        for j, value in enumerate(curr):
            assert value % (9 if j % 2 else 121), (signs, n, j)
            count += 1
        if n < orders:
            new = []
            for i in range(len(curr)-2):
                num = curr[i]*curr[i+2] - curr[i+1]**2
                v, r = divmod(num, prev[i+2])
                assert not r
                new.append(v)
            prev, curr = curr, new
    return count


if __name__ == "__main__":
    verify_table()
    total = sum(test(signs) for signs in product((-1, 1), repeat=6))
    print("Table, quadratic forms and", total, "shifted determinants verified.")
