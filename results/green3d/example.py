"""Check a full 16-interior-site system via independent affine elimination."""
from mesh import F, eps, product, references, transform, scale


def solve(M, Y):
    rows = [list(map(F, row + z)) for row, z in zip(M, Y)]
    det = F(1)
    for i in range(len(M)):
        j = next(j for j in range(i, len(M)) if rows[j][i])
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            det = -det
        d = rows[i][i]
        det *= d
        rows[i] = [v/d for v in rows[i]]
        for j in range(len(M)):
            if i != j:
                rows[j] = [u-rows[j][i]*v for u,v in zip(rows[j], rows[i])]
    return det, [r[len(M):] for r in rows]


def check():
    # H=1/3. The full domain is the sheared reference box.
    corners, nodes, regular, cells = references()
    free = [scale(p,eps) for p in nodes] + corners
    for s in product((-2,0,2), repeat=3):
        if any(s):
            for T in regular:
                cells.append([tuple(t+u for t,u in zip(s,v)) for v in T])
    assert len(cells) == 200
    I = [[int(i == j) for i in range(4)] for j in range(4)]
    M = [[F(0)]*16 for _ in free]
    for T in cells:
        det, B = solve([[1, *scale(transform(v), F(1,3))] for v in T], I)
        for i, x in enumerate(T):
            if x not in free:
                assert max(map(abs,x)) == 3
                continue
            for j, y in enumerate(T):
                if y in free:
                    M[free.index(x)][free.index(y)] += abs(det)/6*sum(
                        r[i]*r[j] for r in B[1:])
    rhs = [[int(i == 0)] for i in range(16)]
    _, G = solve(M, rhs)
    assert all(sum(a*g[0] for a,g in zip(r,G)) == f[0] for r,f in zip(M,rhs))
    assert G[0][0]>0 and -34 < G[1][0]/3 < -33
    print('16 unknowns, 200 tetrahedra. Exact solve and residual passed.')
    print('H G(0), H G(Y) approximate', float(G[0][0]/3), float(G[1][0]/3))


if __name__ == '__main__':
    check()
