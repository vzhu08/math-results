"""Recheck the algebra of Sections 2 and 3 over rational function fields."""
import sympy as S
from check import system, t

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

a, z, s, q, x, y, l, h, f, j = S.symbols("a z s q x y l h f j")


def equal(u, v):
    residue = S.expand(S.together(u - v).as_numer_denom()[0])
    assert residue == 0, residue


def radicals_zero(expr, first, second):
    """Clear denominators and reduce modulo f^2=first, j^2=second."""
    num = S.together(expr).as_numer_denom()[0]
    rem = S.rem(num, f**2 - first, f)
    equal(S.rem(rem, j**2 - second, j), 0)


# Product of the two Stieltjes transforms, f=S(X), j=S(Y).
G = (x/f - y/j)/(x-y)
H = (x**2/f - y**2/j)/(x-y) - 1
radicals_zero(G*(H-l*G)+G -
              (x**2/(x-h)+y**2/(y-h)-x*y*(x+y-2*l)/(f*j))/(x-y)**2,
              (x-l)*(x-h), (y-l)*(y-h))
equal(x**2/(x-h)+y**2/(y-h), x+y+2*h+h**2*(x+y-2*h)/((x-h)*(y-h)))

# Treat s^2=d as an independent parameter. Compare coefficients of 1/P.
B = h**2/(h**2-s**2)
Q = lambda u: s**2-u*q+u**2
weight = lambda u: u/(2*(u-h))
equal(B+weight(s)+weight(-s), 1)
equal((q+2*h+h**2*(q-2*h)/Q(h)-s**2*(q-2*l)/z)/(q**2-4*s**2),
      B/(q-h-s**2/h) + sum(weight(v)*(1-(v-l)*(v-h)/z)/(q-2*v)
                             for v in (s, -s)))

# Here f=sqrt(Q_l), j=sqrt(Q_h). The constant scale drops out.
U = (s-h)*f + (s-l)*j
Up = -(s-h)*l/(2*f) - (s-l)*h/(2*j)
radicals_zero(2*Up/U - (1-(s-l)*(s-h)/(f*j))/(q-2*s), Q(l), Q(h))
print("Transform product, partial fractions and logarithmic primitive agree.", flush=True)

r = t**2
c, g, l, h = 1+r, 1-r, (1-t)**2, (1+t)**2
m = 2*r*c
d = 2*g+m*a
q0 = 3+r+a*r-1/a
W = lambda v: v*(1-v)/(1+v)
X = c+t*(z+1/z)
equal((1-a*W(t*z))*(1-a*W(t/z)), a*(X+d/X-q0))
F = (1-t)*(1-a*W(-t))
J = (1+t)*(1-a*W(t))
for arg, val in [(l, F), (h, J)]:
    equal(val**2, a*(d-arg*q0+arg**2))

# Eliminate a rather than reducing a second radical.
R = lambda v: (v-2)**2*(v+g)/(2*c*(v-g))
alpha = (s**2-2*g)/m
equal(((s-h)*F+(s-l)*J).subs(a, alpha)/(2*(s-g)), R(s))
equal(1+alpha*r*(s-3-r)/(s-g), R(s))
equal(R(s)*R(-s), (1-alpha*r)**2)
L, M, N = S.symbols("L M N")
equal(B.subs("h", h)*L + sum(weight(v)*(M+v*N) for v in (s, -s)),
      M+h*N + h**2/(s**2-h**2)*(M+h*N-L))
print("Factorization, endpoint values and expression for t C agree.", flush=True)

# Work in (s,t) with a=(s^2-2g)/m. The independent symbol N represents
# (log(R(s))-log(R(-s)))/(2s). First take partial derivatives in s,t.
D = lambda v: v.diff(t)
ds, dt = [S.cancel((R(s).diff(k)/R(s)-R(-s).diff(k)/R(-s))/(2*s))
          for k in (s, t)]
ds -= N/s
u, v, w = (1+t)/(t*(1-t)), 1/r, -g/(2*r)
A = (h**2-2*g)/m
Na = S.cancel(ds*m/(2*s))
Nt = S.cancel(dt + ds*(2*D(g)+alpha*D(m))/(2*s))
# N_a and N_t are even in s. Convert to (a,t) by reduction.
def in_a(expr):
    p1, p2 = S.fraction(S.cancel(expr))
    p1, p2 = (S.rem(p, s**2-d, s) for p in (p1, p2))
    assert not (p1.has(s) or p2.has(s))
    return S.cancel(p1/p2)


Na, Nt = map(in_a, (Na, Nt))
equal(Na, m*(4/(d-4)-2*g/(d-g**2)-N)/(2*d))
base, euler = system()
assert base == S.Matrix([[h**2/m, h, 0, 1, 0, 0]])/t
# Recover the integrands of the two rows before taking factorials.
# In either row <N_a> = <N>, since N vanishes at a=0.
e = S.Matrix([0, N, 1/(a-u), 1/(a-v), 1/(a-w), 1])
rhs = euler*e/t
equal(Nt, rhs[1] - D(-2*g/m)*(Na-N))
delta = lambda p: (D(A)-D(p))/(a-p)-D(p)/p
transport = delta(v)-delta(u)+D(h)*N+h*(Nt+D(A)*Na)
equal(transport, (a-A)*(rhs[0]+euler[0, 1]/t*(Na-N)))
equal(euler[0, 0]/t, -D(A))
equal(euler[1, 0], 0)
for i, p in enumerate((u, v, w), 2):
    equal(rhs[i], -D(p)*(e[i]+1/p))
    equal(euler[i, 0], 0)
assert euler[5, :] == S.zeros(1, 6)
print("N derivatives and both transported rows agree with check.system().")
