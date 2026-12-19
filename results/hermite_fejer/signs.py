"""Exact Bernstein checks for the two Gaussian Fejer rules through order 89.

Run with assertions enabled. Floating-point arithmetic only suggests
brackets or formats diagnostics. All sign decisions use integers or
fractions. See Section 3 of the paper for analytic error bounds.
"""
from fractions import Fraction as Q
from math import cos, pi, factorial

D, S, L = 45, 10**16, 10**21


def values(A, kind, n):
    # P_k(A/S) S^k exactly, P=T or U.
    v = [1, kind*A]
    for _ in range(2, n+1):
        v.append(2*A*v[-1]-S*S*v[-2])
    return v


def roots(kind, n):
    prev = S+1
    for j in range(n):
        angle = pi*((j+.5)/n if kind == 1 else (j+1)/(n+1))
        # Integer sign tests below certify all n distinct roots.
        a = round(S*cos(angle))
        lo, hi = a-100, a+100
        assert -S < lo < hi < prev
        prev = lo
        sign = (-1)**j
        assert sign*values(lo,kind,n)[n] < 0 < sign*values(hi,kind,n)[n]
        while hi-lo > 1:
            mid = (lo+hi)//2
            if sign*values(mid,kind,n)[n] < 0:
                lo = mid
            else:
                hi = mid
        yield lo


def moments(kind, n):
    # Coefficients of P_j(2u-1), in increasing powers of u.
    old, p = [], [1]
    for j in range(n):
        yield [sum(Q(x, i+2*k+1) for i,x in enumerate(p)) for k in range(D+1)]
        a = kind if j == 0 else 2
        f = [-a*x for x in p]+[0]
        for i,x in enumerate(p):
            f[i+1] += 2*a*x
        for i,x in enumerate(old):
            f[i] -= x
        old,p = p,f


def table(kind, n, Z):
    # Column j contains the rounded Bernstein coefficients times L.
    cols = []
    for j, moments_j in enumerate(moments(kind,n)):
        a = 2 if kind == 1 and j else 1
        col = []
        for i in range(D+1):
            factor, total = Q(a), Q(0)
            for k in range(i+1):
                total += factor*moments_j[k]
                if k < i:
                    factor *= -Z*(i-k)/((k+1)*(D-k))
            col.append(round(L*total))
        cols.append(col)
    return list(zip(*cols))


def bern(rows, kind, n, A):
    # Return coefficients scaled by L squared.
    seq = values(A,kind,n)
    p = [round(Q(L*seq[j], S**j)) for j in range(n)]
    return [sum(x*y for x,y in zip(p,row)) for row in rows]


def at(b, z, Z):
    # Evaluate by rational de Casteljau recursion.
    x = z/Z
    for _ in range(D):
        b = [(1-x)*s+x*t for s,t in zip(b,b[1:])]
    return b[0]


for kind, Z, critical, lo, hi in [(1,Q(18,5),3,Q(187,100),Q(188,100)),
                                  (2,Q(99,20),4,Q(222,100),Q(2224,1000))]:
    rows = table(kind,89,Z)
    least, who = L**2, None
    for n in range(1,90):
        for j,A in enumerate(roots(kind,n)):
            b = bern(rows,kind,n,A)
            if (n,j) == (critical,0):
                if kind == 2:
                    Z2 = Q(51,10)
                    b = bern(table(kind,n,Z2),kind,n,A)
                else:
                    Z2 = Z
                print('crit',kind,float(max(t-s for s,t in zip(b,b[1:]))/L**2),
                      float(at(b,lo**2,Z2)/L**2),float(at(b,hi**2,Z2)/L**2))
                assert max(t-s for s,t in zip(b,b[1:])) < -L**2//10**6
                assert at(b,lo**2,Z2) > L**2//10**6
                assert at(b,hi**2,Z2) < -L**2//10**6
            else:
                if min(b) < least:
                    least, who = min(b), (n,j)
    print("Minimum noncritical coefficient, kind / (order, index) / value:",
          kind, who, least/L**2)
    assert least > L**2//10**5

# At z = 5.1 the two-node second-kind rule already fails.
A = next(roots(2,2))
assert bern(table(2,2,Q(51,10)),2,2,A)[-1] < -L**2//10**5


# Refine both first zeros directly in the two quadratic fields.
def critical(kind, c):
    # K = P(u) + sqrt(d) Q(u) at the largest node.
    if kind == 1:
        p, q, d = (2,-8,8), (-1,2), 3
    else:
        p, q, d = (Q(-5,2),34,-88,64), (Q(1,2),-6,8), 5
    def integral(poly):
        return sum(Q(v,2*k+i+1)*(-c*c)**k/factorial(k)
                   for k in range(D+1) for i,v in enumerate(poly))
    A, B = integral(p), integral(q)
    lo, hi = Q(1), Q(3)
    for _ in range(96):
        mid = (lo+hi)/2
        if mid*mid < d:
            lo = mid
        else:
            hi = mid
    return min(A+B*lo,A+B*hi), max(A+B*lo,A+B*hi)


for kind, num in [(1,18703597804),(2,22211064678)]:
    left, right = Q(num,10**10), Q(num+1,10**10)
    assert critical(kind,left)[0] > Q(1,10**13)
    assert critical(kind,right)[1] < -Q(1,10**13)
    print("First zero for kind",kind,"bracketed between",left,"and",right)
