"""Exact small-integer checks for the curvature -1 surface construction."""


def f(t):
    return (t * t - 4) * (t - 3) - 1


def roots(p):
    return [i for i in range(p) if f(i) % p == 0]


def test_field():
    for p in [2, 3, 5, 11, 17, 41, 107]:
        assert all(p % d for d in range(2, p))
    b, c, d = -3, -4, 11
    disc = b*b*c*c - 4*c**3 - 4*b**3*d - 27*d*d + 18*b*c*d
    assert disc == 697 == 17 * 41
    assert 4 * disc < 54**2  # 2 sqrt(disc)/9 < 6
    assert [f(i) for i in (-2, 0, 2, 3, 4)] == [-1, 11, -1, -1, 11]
    assert not roots(2) and not roots(3)
    assert roots(5) == [1] and f(1) == 5
    assert 0 in roots(11)
    assert pow(2, 5, 11) == pow(-4, 5, 11) == 10
    assert 51 in roots(107)
    assert pow(7, 2, 107) == 51 - 2 and pow(38, 2, 107) == 51 + 2
    assert pow(-1, 53, 107) == 106
    assert [m for m in (2, 3, 4, 6) if 106 % m == 0] == [2]
    assert len([i for i in range(107) if (i*i - 51*i + 1) % 107 == 0]) == 2


def test_local_sum():
    for q in (2, 3, 5, 8, 11, 107):
        for sign in (-1, 1):
            total = 1
            for k in range(1, 40):
                total += sign**k * q**(k-1) * (q - sign)
                assert total == (sign * q)**k


if __name__ == "__main__":
    test_field()
    test_local_sum()
    print("Field certificates and sample local mass sums passed.")
