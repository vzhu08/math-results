"""Contraction certificate for seven dihedral orbits, using only rationals."""
from fractions import Fraction as Q
from math import factorial

# First two axis sums, three diagonal sums, two generic (sum, product)
# pairs in squared coordinates, then seven orbit masses for probability area.
CENTER = """
0.43323803065404989873247528093242674011011853
1.1795179795764508841917861113247556016967957
0.12181614891593857231197610401838169240620602
0.68359889968203346104996817697526912818399346
2.0052057951031986890636676278040256384355157
0.9033206264564910616220082643154193789765517
0.075255564687566236553497594245083041410137576
1.4197556458853113552171179536970854925061525
0.47997144972847424536611416386812632843301808
0.19244386747039573154612461579772376490885291
0.0056561696937636438454983091484305470128038741
0.22812517591253605860839004991046570193105893
0.20030255962213806270244839747972922824049715
0.0051668329797729692549314436481158726245249965
0.23499385394898283496927848911430049894754203
0.1333115403724106990733286949012343863347201
"""
z = list(map(Q, CENTER.split()))
rho = Q(1, 10**18)
assert len(z) == 16 and all(rho < x < 3-rho for x in z)
assert z[0]+rho < 1 < z[1]-rho and z[4]-rho > 2
assert z[2]+rho < z[3]-rho < z[4]-3*rho
assert z[5]+rho < z[7]-rho
for t in (5, 7):
    assert (z[t]-rho)**2 > 4*(z[t+1]+rho)
    assert z[t]+rho < 2 and 1-(z[t]+rho)+(z[t+1]-rho) > 0


def row(i, j):
    target = sum(Q(factorial(i), factorial(t)*factorial(i-t)
                   * (2*(t+j)+1) * (2*(i-t+j)+1)) for t in range(i+1))
    grad = [Q(0)]*16
    for orbit, t in enumerate([0, 1, 2, 3, 4, 5, 7]):
        if orbit < 2 and j:
            continue
        generic = orbit >= 5
        ex = i if generic else i+2*j
        ey = j if generic else 0
        value = z[t]**ex * z[t+1]**ey / (1 if generic else 4**j)
        grad[9+orbit] = value
        grad[t] = z[9+orbit]*ex*value/z[t]
        if generic:
            grad[t+1] = z[9+orbit]*ey*value/z[t+1]
    return grad, sum(grad[t]*z[t] for t in range(9, 16))-target


J, F = zip(*(row(i,j) for j in range(4) for i in range(7-2*j)))
A = [r+[Q(i == j) for j in range(16)] for i,r in enumerate(J)]
for i in range(16):
    k = next(k for k in range(i,16) if A[k][i])
    A[i], A[k] = A[k], A[i]
    A[i] = [x/A[i][i] for x in A[i]]
    for k in range(16):
        if i != k:
            A[k] = [x-A[k][i]*y for x,y in zip(A[k], A[i])]
assert all(A[i][j] == (i == j) for i in range(16) for j in range(16))
norm = max(sum(map(abs,r[16:])) for r in A)
err = max(map(abs,F))
assert norm < 10**10 and err < Q(1,10**38)
assert norm * err < rho/2
assert norm * 7 * 42 * 3**5 * rho < Q(1,2)
print("36 nodes: exact contraction and orbit separation passed.")
