"""Construct a degree-15 rule by three exact Gaussian steps (SymPy 1.14)."""
import sympy as s

a, b = s.symbols("a b")
d = a**2-4*b
Q = s.Rational


def moment(i,j=0):
    return sum(Q(s.binomial(i,k), (2*k+2*j+1)*(2*(i-k)+2*j+1))
               for k in range(i+1))


def tilted(i,j=0):
    return moment(i+2,j)-4*moment(i,j+1)


def gauss(values, brackets, signature=None):
    n = len(brackets)
    assert len(values) == 2*n
    H = s.Matrix(n,n,lambda i,j: values[i+j])
    v = -H.inv()*s.Matrix(values[n:])
    p = a**n + sum(v[i]*a**i for i in range(n))
    assert all(sum(v[i]*values[i+j] for i in range(n))+values[n+j] == 0
               for j in range(n))
    for lo in brackets:
        assert p.subs(a,Q(lo,100))*p.subs(a,Q(lo+1,100)) < 0

    def evaluate(f):
        num, den = s.cancel(f).as_numer_denom()
        r = s.rem(num*s.invert(den,p,a),p,a,domain=s.QQ)
        return sum(r.expand().coeff(a,i)*values[i] for i in range(n))

    print("Polynomial:",p)
    minors = [H[:k,:k].det() for k in range(1,n+1)]
    print("Leading minors:",minors)
    assert [s.sign(t) for t in minors] == (signature or [1]*n)
    return evaluate


# Tilt by b*d. A line in (a,b) matches the b and ab moments.
g = gauss([tilted(i,1) for i in range(4)], [85,136])
B = Q(3,5)*a-Q(3,7)
D = a**2-4*B
assert all(g(a**i*B) == tilted(i,2) for i in range(2))
for k in [85,136]:
    lo, hi = Q(k,100), Q(k+1,100)
    assert B.subs(a,lo)>0 and lo**2>4*B.subs(a,hi)
    assert hi<2 and 1-hi+B.subs(a,lo)>0

# Tilt the remaining functional by d to select the axes.
axis = gauss([tilted(i)-g(a**i/B) for i in range(6)], [40,95,173], [1,1,-1])

# All remaining moments are diagonal.
diag = gauss([moment(i)-g(a**i/(B*D))-axis(a**i/a**2) for i in range(8)],
             [9,52,117,174])
for j in range(4):
    for i in range(8-2*j):
        total = g(a**i*B**j/(B*D)) + diag(a**(i+2*j)/4**j)
        if j == 0:
            total += axis(a**i/a**2)
        assert total == moment(i,j)
print("All twenty invariant equations hold over the rationals.")

# Alternate pattern with three diagonals. Their b-tilted data are forced.
diagonal3 = gauss([moment(i,1)-g(a**i/D) for i in range(6)], [45,113,173])
m = [moment(i)-g(a**i/(B*D))-4*diagonal3(a**i/a**2) for i in range(8)]
H = s.Matrix(4,4,lambda i,j: m[i+j])
coeff = -H.inv()*s.Matrix(m[4:])
quartic = a**4+sum(coeff[i]*a**i for i in range(4))
assert s.discriminant(quartic,a) < 0
print("Alternate axis quartic has negative discriminant:",quartic)
