"""Verify the finite 3-adic certificate for the local test of MO 446494."""

from pathlib import Path


def multiply(p, q):
    """Ordinary integer polynomials, constant coefficient first."""
    result = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            if x and y:
                result[i + j] += x * y
    return result


def combine(terms, size):
    result = [0] * size
    for multiplier, p in terms:
        for j, value in enumerate(p):
            result[j] += multiplier * value
    return result


def delta(p):
    cube = multiply(multiply(p, p), p)
    q = combine([(1, p), (-1, cube)], len(cube))
    assert all(x % 3 == 0 for x in q)
    return [x // 3 for x in q]


def make_basis():
    # Substitution X = 9T keeps all ordinary coefficients integral.
    x = [0, 9]
    u = delta(x)
    generators = {1: x, 3: u, 9: delta(u)}
    basis = [[1]]
    for n in range(1, 351):
        step = 9 if n % 9 == 0 else 3 if n % 3 == 0 else 1
        basis.append(multiply(basis[n - step], generators[step]))
        assert len(basis[n]) == n + 1 and basis[n][-1]
    return basis


def weight(row, n):
    # Rows a,d and the output round up. Rows b,c round down.
    return 3 ** ((n // 9 + int(row in (0, 3))) // 2)


def normalized(p, basis):
    """Convert one ordinary polynomial to weighted output coordinates."""
    assert len(p) <= 351
    work = p + [0] * (351 - len(p))
    result = [0] * 351
    for n in reversed(range(351)):
        if work[n]:
            c, rem = divmod(work[n], basis[n][-1])
            assert rem == 0
            result[n], rem = divmod(c, weight(0, n))
            assert rem == 0
            for i, value in enumerate(basis[n]):
                if value:
                    work[i] -= c * value
    assert not any(work)
    return result


def check_image(columns):
    """Check that the column span modulo nine contains every triple."""
    matrix = [bytearray(x % 9 for x in col) for col in columns]
    assert len(matrix) == 468 and all(len(col) == 351 for col in matrix)
    count = 0
    for modulus, expected in [(9, 328), (3, 351)]:
        for j in range(351):
            pivot = next((i for i in range(count, 468) if matrix[i][j] % 3), None)
            if pivot is None:
                continue
            matrix[count], matrix[pivot] = matrix[pivot], matrix[count]
            a = matrix[count][j]
            inv = next(z for z in range(modulus) if (z * a) % modulus == 1)
            col = bytearray((x * inv) % modulus for x in matrix[count])
            matrix[count] = col
            for i in range(count + 1, 468):
                factor = matrix[i][j]
                if factor:
                    matrix[i] = bytearray(
                        (x - factor * y) % modulus for x, y in zip(matrix[i], col)
                    )
            count += 1
        assert count == expected
        print(f"Cumulative column pivots after modulus {modulus}: {count}")
        if modulus == 9:
            # These columns vanish at every earlier pivot position.
            for i in range(count, 468):
                assert all(x % 3 == 0 for x in matrix[i])
                matrix[i] = bytearray(x // 3 for x in matrix[i])


def verify(path):
    if not __debug__:
        raise RuntimeError("This check requires Python assertions")
    groups = path.read_text(encoding="ascii").split()
    assert len(groups) == 52 and all(len(word) == 9 for word in groups)
    seed = ["0123456789ABCDEFGHIJKLMNOPQ".index(digit) for digit in "".join(groups)]
    basis = make_basis()
    inputs = []
    for row in range(4):
        block = seed[117 * row : 117 * (row + 1)] + [-int(row == 2)]
        terms = ((x * weight(row, j), basis[j]) for j, x in enumerate(block))
        inputs.append(combine(terms, 118))
    signs = [[1, s, t, s * t] for s in (1, -1) for t in (1, -1)]
    polys = [combine(zip(row, inputs), 118) for row in signs]
    assert all(p[-1] for p in polys)
    squares = [multiply(p, p) for p in polys]
    cubes = [(1, multiply(p, q)) for p, q in zip(polys, squares)]
    residual = combine(cubes + [(-9, [0, 1])], 352)
    assert residual.pop() == 0
    assert all(x % 27 == 0 for x in normalized(residual, basis))
    print("All 351 normalized coefficients vanish modulo 27")
    columns = []
    for row in range(4):
        terms = ((3 * h[row], p) for h, p in zip(signs, squares))
        derivative = combine(terms, 235)
        for j in range(117):
            w = weight(row, j)
            column = [w * x for x in multiply(derivative, basis[j])]
            columns.append(normalized(column, basis))
    check_image(columns)


if __name__ == "__main__":
    verify(Path(__file__).with_name("seed.txt"))
