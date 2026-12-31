"""Exact finite checks for the signed tents in paper.tex, with no proof credit."""

from fractions import Fraction


def check_profile():
    # Keep the next block for the boundary term in the last complete one.
    profile = [0]
    blocks = []
    r = 1
    for k in range(1, 258):
        if (r + 1) ** 4 <= k:
            r += 1
        first = len(profile)
        profile.extend(
            (-2) ** (k - 1) * min(2 * j - 1, 2 * (6 * r - 2 * j + 1))
            for j in range(1, 3 * r + 1)
        )
        blocks.append((k, first, r))

    b = [0] + [
        Fraction(profile[i - 1] + profile[i + 1], profile[i])
        for i in range(1, len(profile) - 1)
    ]
    for k, first, r in blocks[:-1]:
        last = first + 3 * r - 1
        sites = range(first, last + 1)
        corners = {
            2 * r: 2 - Fraction(3, 4 * r - 1),
            2 * r + 1: 2 - Fraction(3, 4 * r - 2),
        }
        for i in sites:
            assert b[i] == (3 if i == 1 else corners.get(i - first + 1, 2))
            assert Fraction(1, 2) <= b[i] <= 3
            assert (profile[i] * profile[i + 1] < 0) == (i == last)
        scale = 4 ** (k - 1)
        edges = sum(Fraction(1, abs(profile[i] * profile[i + 1])) for i in sites)
        mass = sum(profile[i] ** 2 * b[i] / i for i in sites)
        assert scale * edges <= Fraction(7, 8)
        assert mass <= Fraction(144 * scale * r ** 3, k)
    return profile, b


def check_inverse(profile, b, size):
    # Remove the diagonal factors sqrt(d_i) to work entirely over the rationals.
    tail = [Fraction(0)] * (size + 2)
    for i in range(size, 0, -1):
        tail[i] = tail[i + 1] + Fraction(1, profile[i] * profile[i + 1])

    def entry(i, j):
        return tail[max(i, j)] * profile[i] * profile[j]

    for i in range(1, size + 1):
        for j in range(1, size + 1):
            product = b[i] * entry(i, j) - entry(i - 1, j) - entry(i + 1, j)
            assert product == int(i == j)


if __name__ == "__main__":
    s, diagonal = check_profile()
    for degree in list(range(1, 31)) + [50, 51, 52]:
        check_inverse(s, diagonal, degree)
    print("256 blocks and 33 finite inverses checked exactly.")
