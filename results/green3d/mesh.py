"""Rational certificate for the central and translated tetrahedra."""
from fractions import Fraction as F
from itertools import combinations, permutations, product


q, eps, b = F(1,1000), F(1,10000), F(6,5)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i, j in [(1,2), (2,0), (0,1)])


def star(v, T):
    """Gradient of the nodal basis function and unsigned volume."""
    a, b, c = [p for p in T if p != v]
    w = cross(minus(b, a), minus(c, a))
    den = dot(w, minus(v, a))
    return tuple(F(x, den) for x in w), F(abs(den), 6)


def sphere(T):
    # Affine interpolation of |x|² has gradient twice the circumcenter.
    C = tuple(sum(dot(v, v)*star(v, T)[0][i] for v in T)/2 for i in range(3))
    R = dot(minus(T[0], C), minus(T[0], C))
    assert all(dot(minus(v, C), minus(v, C)) == R for v in T)
    return C, R


def transform(x):
    return tuple(u - q*(sum(x)-u) for u in x)


def scale(x, s):
    return tuple(t*s for t in x)


def inner():
    axial = [(-1,0,0), (0,0,0), (2,0,0), (3,0,0)]
    ring = [(1,b,0), (1,0,b), (1,-b,0), (1,0,-b)]
    nodes = axial[1:3] + [axial[0], axial[-1]] + ring
    cells = [(a, z, u, v) for a, z in zip(axial, axial[1:])
             for u, v in zip(ring, ring[1:]+ring[:1])]
    return nodes, cells


def assemble(vertices, cells):
    A = [[F(0)]*len(vertices) for _ in range(2)]
    for T in cells:
        for i, x in enumerate(vertices[:2]):
            if x not in T:
                continue
            g, vol = star(x, T)
            for y in T:
                A[i][vertices.index(y)] += dot(g, star(y, T)[0])*vol
    a, c = A[0][:2]
    assert A[1][:2] == [c, a] and all(sum(row) == 0 for row in A)
    det = a*a-c*c
    W = [[(c*r-a*l)/det for l, r in zip(A[i][2:], A[1-i][2:])]
         for i in range(2)]
    assert all(sum(row) == 1 for row in W)
    return A, -c/det, W


def references():
    nodes, cells = inner()
    dirs = {(0,-1):nodes[2], (0,1):nodes[3], (1,1):nodes[4],
            (1,-1):nodes[6], (2,1):nodes[5], (2,-1):nodes[7]}
    corners = list(product((-1,1), repeat=3))
    template = [tuple(scale(v, eps) for v in T) for T in cells]
    # Choose 1, 2 or 3 signed coordinates. Join their patch vertices
    # to a monotone simplex on the complementary face of the cube.
    regular = []
    for m in range(4):
        for J in combinations(range(3), m):
            for signs in product((-1,1), repeat=m):
                fixed = dict(zip(J,signs))
                for order in permutations(i for i in range(3) if i not in J):
                    path = [tuple(fixed.get(i, 1 if i in order[:l] else -1)
                                  for i in range(3)) for l in range(4-m)]
                    anchors = [scale(dirs[i,s], eps) for i, s in fixed.items()]
                    (template if m else regular).append(tuple(anchors+path))
    assert len(regular) == 6 and len(template) == 44
    return corners, nodes, regular, template


def check_cells(cells, nodes, radius, displacement):
    assert len(set(nodes)) == len(nodes)
    assert len({frozenset(T) for T in cells}) == len(cells)
    assert all(len(set(T)) == 4 and set(T) <= set(nodes) for T in cells)
    total = F(0)
    margin = F(100)
    for U in cells:
        T = tuple(map(transform, U))
        C, R = sphere(T)
        assert dot(C,C) <= displacement**2 and R <= radius**2
        scores = [dot(minus(transform(p),C), minus(transform(p),C))-R
                  for p in nodes if p not in U]
        assert min(scores)>0, (U,min(scores))
        margin = min(margin, min(scores))
        total += star(T[0], T)[1]
    assert total == 8*(1-2*q)*(1+q)**2
    return margin


def run():
    corners, nodes, regular, template = references()
    frames = corners + [scale(v,eps) for v in nodes]
    central = check_cells(template, frames, F(8,5), F(8,5))
    exterior = check_cells(regular, corners, F(9,5), F(1,50))
    assert central == F(5500011,625000000000000) and exterior == F(1999,125000)
    print('squared empty-ball margins', central, exterior)
    # Check the exact star and the two large cells at each anchor.
    x, y = frames[8:10]
    assert [T for T in template if x in T or y in T] == template[:12]
    for p in frames[10:]:
        assert sum(T[0] == p for T in template[12:24]) == 2
    for T in template[12:24]:
        assert star(transform(T[0]), list(map(transform,T)))[1] >= F(1,2)
        for u in T[1:]:
            z = transform(minus(u,T[0]))
            assert dot(z,z) < 4
    # Remove the common physical length eps*H from the stiffness rows.
    A, inv, W = assemble([transform(v) for v in nodes],
                         [tuple(map(transform,T)) for T in inner()[1]])
    k = F(998003,998000)
    a, c, d = F(186,25), F(14,75), -F(272,75)
    assert A == [[k*t for t in row] for row in
                 [[a,c,d,0,-1,-1,-1,-1], [c,a,0,d,-1,-1,-1,-1]]]
    assert inv == -F(32746875,9704581172)
    assert W == [[F(t,572) for t in row] for row in
                 [[279,-7,75,75,75,75], [-7,279,75,75,75,75]]]
    mass = F(293,286)
    assert all(sum(map(abs,row)) == mass for row in W)
    assert inv/eps < -33 and 25*mass**2 < 27 and inv/eps + 25*mass**2 < -5
    print('scaled inverse entry', inv/eps, 'harmonic mass', mass)
    print('passed', len(template), 'central and', len(regular), 'exterior cells')


if __name__ == '__main__':
    run()
