"""Exact finite checks for the opposite-vertex flux and graded obstruction."""
import sys
from collections import Counter, defaultdict


def graded(n):
    """Integer units of 1/(2 n^3), with outer and inner widths n^-2, n^-3."""
    m, width = 2 * n**3, 2 * n
    squares = []
    triangles = []

    def tile(x, y, w):
        if 0 <= x < m and 0 <= y < m:
            for i in range(x, x + w, 2):
                for j in range(y, y + w, 2):
                    a, b, c, d = (i, j), (i + 2, j), (i, j + 2), (i + 2, j + 2)
                    if (2*i < m) == (2*j < m):
                        triangles.extend([(a, b, d), (a, d, c)])
                    else:
                        triangles.extend([(a, b, c), (b, d, c)])
            return
        if w > 2 and max(-x - w, -y - w, x - m, y - m) == 0:
            for i in (x, x + w // 2):
                for j in (y, y + w // 2):
                    tile(i, j, w // 2)
        else:
            squares.append(((x, y), (x+w, y), (x+w, y+w), (x, y+w)))

    for i in range(-m, 2*m, width):
        for j in range(-m, 2*m, width):
            tile(i, j, width)
    corners = {v for t in squares + triangles for v in t}
    for s in squares:
        center = mid(s[0], s[2])
        for a, b in zip(s, s[1:] + s[:1]):
            c = mid(a, b)
            if c in corners:
                triangles.extend([(a, c, center), (c, b, center)])
            else:
                triangles.append((a, b, center))
    return m, triangles


def mid(a, b):
    return ((a[0]+b[0]) // 2, (a[1]+b[1]) // 2)


def cross(a, b):
    return a[0]*b[1] - b[0]*a[1]


def check(n):
    m, triangles = graded(n)
    faces = defaultdict(list)
    mass, flux = Counter(), Counter()
    for t in triangles:
        area2 = sum(cross(t[i-1], t[i]) for i in range(3))
        assert area2 > 0
        for i, v in enumerate(t):
            a, b = t[i-2], t[i-1]
            e = min(a, b), max(a, b)
            assert (a[0]-b[0])**2 + (a[1]-b[1])**2 <= 4*area2
            faces[e].append((a, b, v))
            mass[v] += area2
            flux[v] += cross(a, b)
    assert sum(mass.values()) == 54*m*m
    for v in mass:
        if all(-m < x < 2*m for x in v):
            assert mass[v] == flux[v]
    defects = 0

    # Samples of a C^3 half-shift pair, multiplied by m^7.
    def f(x):
        k = max(0, 2*min(x, m-x))
        return k**4 * (35*m**3 - 84*m*m*k + 70*m*k*k - 20*k**3)

    def u(a):
        return f(a[0])*f(a[1])

    for (a, b), sides in faces.items():
        if len(sides) == 1:
            assert any(a[i] == b[i] and a[i] in (-m, 2*m) for i in (0, 1))
        else:
            assert len(sides) == 2 and sides[0][:2] == sides[1][1::-1]
        if u(a) or u(b) or all(0 < a[i]+b[i] < 2*m for i in (0, 1)):
            assert all((a[i]+b[i]) % 2 == 0 for i in (0, 1))
            defects += 2*u(mid(a, b)) - u(a) - u(b)
    assert defects == -2*m**14
    print(n, len(triangles), len(faces), "oriented incidence, flux, shape, defect -1")


if __name__ == "__main__":
    for n in ((2, 4, 8) if '--large' in sys.argv else (2, 4)):
        check(n)
