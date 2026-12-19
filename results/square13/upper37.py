"""Exact contraction certificate for a 37-node rule on the open square."""
from fractions import Fraction as Q
from math import factorial

# Table A1 of Zaidi, Preprints 202612.0607v1, degree 13 entry.
# One origin, one axis, two diagonal and three generic orbits.
xs = list(map(Q, """
.69645988570391778516
.93742307805723498267
.37647912006287324046
.96875245055491799431 .79671740728711697262
.95019743043615988956 .27086873547778183817
.80369238892249036815 .56727238197953975405
""".split()))
ws = list(map(Q, """
.29856881607730838768 .21183480187246974432
.010065014920470616473 .25501050423631673810
.032015014277110828212 .070018997538075047623 .12218972566052202626
""".split()))
z = [xs[0]**2, 2*xs[1]**2, 2*xs[2]**2]
for x,y in zip(xs[3::2],xs[4::2]):
    z += [x*x+y*y, x*x*y*y]
z += [ws[0]/4]+ws[1:4]+[2*w for w in ws[4:]]


def row(z, i, j):
    target = sum(Q(factorial(i), factorial(t)*factorial(i-t)
                   * (2*(t+j)+1) * (2*(i-t+j)+1)) for t in range(i+1))
    grad = [Q(0)]*16
    grad[9] = Q(i == j == 0)
    for orbit, t in enumerate([0, 1, 2, 3, 5, 7], 1):
        if orbit == 1 and j:
            continue
        generic = orbit >= 4
        ex = i if generic else i+2*j
        ey = j if generic else 0
        value = z[t]**ex * z[t+1]**ey / (1 if generic else 4**j)
        grad[9+orbit] = value
        grad[t] = z[9+orbit]*ex*value/z[t]
        if generic:
            grad[t+1] = z[9+orbit]*ey*value/z[t+1]
    return grad, sum(grad[t]*z[t] for t in range(9, 16))-target


def inverse(z):
    J, F = zip(*(row(z,i,j) for j in range(4) for i in range(7-2*j)))
    A = [r+[Q(i == j) for j in range(16)] for i,r in enumerate(J)]
    for i in range(16):
        k = next(k for k in range(i,16) if A[k][i])
        A[i], A[k] = A[k], A[i]
        A[i] = [x/A[i][i] for x in A[i]]
        for k in range(16):
            if i != k:
                A[k] = [x-A[k][i]*y for x,y in zip(A[k], A[i])]
    assert all(A[i][j] == (i == j) for i in range(16) for j in range(16))
    return [r[16:] for r in A], F


def refine(z):
    inv, residual = inverse(z)
    return [round(x-sum(a*b for a,b in zip(r,residual)), 42) for x,r in zip(z,inv)]


z = refine(refine(z))
rho = Q(1, 10**18)
assert all(rho < x < 3-rho for x in z)
assert z[0]+rho < 1 and z[2]+rho < z[1]-rho < 2-2*rho
for t in (3, 5, 7):
    assert (z[t]-rho)**2 > 4*(z[t+1]+rho)
    assert z[t]+rho < 2 and 1-(z[t]+rho)+(z[t+1]-rho) > 0
assert min(abs(z[i]-z[j]) for i,j in [(3,5),(3,7),(5,7)]) > 2*rho
inv, residual = inverse(z)
norm = max(sum(map(abs,r)) for r in inv)
err = max(map(abs,residual))
assert norm < 10**10 and err < Q(1,10**38)
assert norm * err < rho/2
assert norm * 7 * 42 * 3**5 * rho < Q(1,2)
print("37 nodes: exact contraction, positivity and strict support passed.")
print("Center times 10^42:", [int(x*10**42) for x in z])
