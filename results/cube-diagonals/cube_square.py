"""A distinct integer example and rational checks for README.md. Python 3.8+."""

from fractions import Fraction as Q


def assemble(a, b, v, w):
    def cubes(seq):
        return sum(x**3 for x in seq)

    A, B = cubes(a), v[0]**3 + w[0]**3
    assert cubes(b) == A
    assert all(x**3 + y**3 == B for x, y in zip(v, w))
    root = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            k = (i + j) % 3
            root[i][j] = a[k] * v[i]
            root[i][5-j] = b[k] * w[i]
            root[5-i][j] = a[k] * w[i]
            root[5-i][5-j] = b[k] * v[i]
    values = {x for row in root for x in row}
    assert len(values) == 36 and min(values) > 0
    assert all(cubes(row) == A*B for row in root)
    assert all(cubes(col) == A*B for col in zip(*root))
    left = cubes(root[i][i] for i in range(6))
    right = cubes(root[i][5-i] for i in range(6))
    assert left + right == 2*A*B
    assert left - right == sum(
        (a[2*i % 3]**3 + b[2*i % 3]**3) * (v[i]**3 - w[i]**3)
        for i in range(3))
    return root, A*B, left, right


def tangent(x, y):
    a, b = x**3, y**3
    u, v = x*(a + 2*b)/(a-b), -y*(2*a + b)/(a-b)
    assert u**3 + v**3 == a+b
    return u, v


def height(x, y):
    z = x/y
    return max(abs(z.numerator), z.denominator)


def run():
    for r in range(1, 21):
        for s in range(-20, 21):
            if not s or abs(s) == r or r**3 + s**3 <= 0:
                continue
            x, y = Q(r), Q(s)
            for _ in range(3):
                u, v = tangent(x, y)
                assert 6 * height(u, v) >= height(x, y)**4
                assert height(u, v) > height(x, y)
                x, y = u, v

    roots, common, main, other = assemble(
        [130, 173, 235], [247, 121, 152],
        [438, 2101, 2034], [2181, 1058, 1269])
    for row in roots:
        print(*row)
    print('Line sum', common, 'diagonals', main, other)
    print('Absolute error', abs(main-common))
    assert abs(main-common) == abs(other-common) == 3100545
    assert abs(main-common)*10**11 < 2*common


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    run()
