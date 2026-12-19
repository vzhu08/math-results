"""A modular unit certificate for the degree-fifteen square lower bound."""
import sympy as s

u, v, a, b = s.symbols("u v a b")
T = [(i,j) for i in range(4) for j in range(4-i)]
M = s.Matrix([[s.Rational(1,(2*(i+k)+3)*(2*(j+l)+1))
               for k,l in T] for i,j in T])
H = M.inv()
V = s.Matrix([u**i*v**j for i,j in T])
W = V.xreplace({u:v,v:u})


def symmetric(poly):
    f, rem, rep = s.symmetrize(poly.expand(),u,v,formal=True)
    assert rem == 0
    return f.subs({rep[0][0]:a,rep[1][0]:b}).expand()


F = symmetric(s.cancel((u*V.dot(H*V)-v*W.dot(H*W))/(u-v)))
G = symmetric(V.dot(H*W))
R = s.resultant(F,G,b)
p = s.Poly(R,a,domain=s.QQ).monic()
assert p.degree() == 18
# Derive d*b+c = 0 without dividing by any expression in a,b.
def coeff(f, j):
    return f.expand().coeff(b,j)


D = (coeff(G,3)*F-coeff(F,3)*G).expand()
E = (coeff(D,2)*G-coeff(G,3)*b*D).expand()
L = (coeff(D,2)*E-coeff(E,2)*D).expand()
d, c = coeff(L,1), coeff(L,0)
assert (d*b+c-L).expand() == 0
J = []
for t in V+W:
    f = symmetric(t)
    assert s.degree(f,b) <= 1
    h = d*f.subs(b,0)-c*f.coeff(b,1)
    J.append(s.Poly(h,a,domain=s.QQ).rem(p))

prime = 1009


def red(t):
    return int(t.p)*pow(int(t.q),-1,prime) % prime


P = [red(t) for t in reversed(p.all_coeffs())]
A = s.Matrix([[red(t.nth(i)) for i in range(18)] for t in J])
B = A.T*H.applyfunc(red)*A
B = [[int(t) % prime for t in row] for row in B.tolist()]


# Finite-field polynomials in ascending order, [] represents zero.
def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def rem(f,g):
    r = f[:]
    inv = pow(g[-1],-1,prime)
    while len(r) >= len(g):
        k = len(r)-len(g)
        m = r[-1]*inv % prime
        for i,v0 in enumerate(g):
            r[k+i] = (r[k+i]-m*v0) % prime
        trim(r)
    return r


def resultant(f,g):
    value = 1
    while g:
        m, n = len(f)-1, len(g)-1
        if n == 0:
            return value*pow(g[0],m,prime) % prime
        r = rem(f,g)
        if not r:
            return 0
        value = (value*(-1)**(m*n)*pow(g[-1],m+1-len(r),prime)) % prime
        f,g = g,r
    return 0


def norm_at(t):
    w = [pow(t,i,prime) for i in range(18)]
    q = trim([sum(r*s0 for r,s0 in zip(row,w)) % prime for row in B])
    return resultant(P,q)


# Interpolate the norm modulo P by the Newton forward formula.
values = [norm_at(i) for i in range(18*17+1)]
N, basis = [0]*18, [1]
for k in range(len(values)):
    for i,r in enumerate(basis):
        N[i] = (N[i]+values[0]*r) % prime
    values = [(y-x) % prime for x,y in zip(values,values[1:])]
    inv = pow(k+1,-1,prime)
    basis = rem(trim([((x-k*y)*inv) % prime
                      for x,y in zip([0]+basis,basis+[0])]),P)
print("Reduced norm:",N)
print("Final resultant:",resultant(P,trim(N)))
assert resultant(P,trim(N)) == 705
