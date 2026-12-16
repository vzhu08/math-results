"""Tests for the chord test and the complete rational polygon interface."""

from soifer import Q, solve_line, certify, det, sub, twice


def family(a, c):
    return [(0, 0), (1, 0), (a, 1), (c, 1 + 1 / a), (0, 1)]


def fixed():
    count = 0
    for k in range(33, 41):
        a = Q(k, 20)
        for j in range(21):
            c = 1 + (a - 1 / a - 1) * Q(j, 20)
            p = family(a, c)
            z = solve_line(p, (1, 0), 1)
            # This line alone becomes critical at a=2.
            if k < 40:
                assert z
                certify(p, z)
                count += 1
            else:
                assert z is None
    print(count, "certificates and 21 critical lines OK")
    p = family(Q(5, 3), 1)
    p[0] = (-Q(1, 5), 0)
    assert det(sub(p[4], p[3]), sub(p[0], p[3])) == Q(22, 25)
    assert twice(p) == Q(58, 15) and 4 * Q(22, 25) < twice(p)
    certify(p, family(Q(5, 3), 1))
    certify(p, solve_line(p, (1, 0), 1))
    print("Extended pentagon OK")


def polygons():
    from allchords import solve

    for p, yes in [
        ([(0, 0), (1, 0), (0, 1)], False),
        ([(0, 0), (1, 0), (1, 1), (0, 1)], False),
        ([(-2, 0), (-1, -1), (1, -1), (2, 0), (1, 1), (-1, 1)], False),
        ([(0, 0), (7, 0), (12, 7), (8, 11), (0, 7)], True),
    ]:
        answer = solve(p, timeout_ms=10000)
        if yes:
            assert answer and answer[0] != "unknown"
            certify(p, answer[-1])
        else:
            assert answer is None, answer
        print(len(p), "sides, S =", 6 if yes else 5, flush=True)


if __name__ == "__main__":
    fixed()
    polygons()
