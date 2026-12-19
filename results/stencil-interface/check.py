"""Exact compact curvature witness at a=2/3 and endpoint checks."""
from fractions import Fraction as F


def column(a, j, n):
    # For input e_j on the right solve B* w=e_j, then B v=w.
    w = {i: (1+a)**2 * (j-i+1) * (-a)**(j-i) for i in range(j+1)}
    v = {}
    for i in range(n+1):
        v[i] = (1+a)**2*w.get(i, 0)-2*a*v.get(i-1, 0)-a*a*v.get(i-2, 0)
    return w, v


def filtered(a, v, i):
    if i < 0:
        return v.get(i, 0)
    b = [1, 2*a, a*a]
    return sum(x*y*v.get(i+j-k, 0) for j, x in enumerate(b)
               for k, y in enumerate(b))/(1+a)**4


for a in (F(1, 3), F(1, 2), F(2, 3)):
    w, v = column(a, 1, 24)
    assert sum(w.values()) == (1+a)**2*(1-2*a)
    assert w[1] == (1+a)**2
    for i in range(-3, 23):
        assert filtered(a, v, i) == int(i == 1)
    print(a, "column mass", sum(w.values()))

# Truncate after index 15. A distant positive atom cancels the moment.
a = F(2, 3)
_, v = column(a, 1, 15)
v[-32] = sum(i*x for i, x in v.items())/32
assert v[-32] > 0 and sum(v.values()) < 0
scale = -4/sum(v.values())
v = {i: scale*x for i, x in v.items()}
assert sum(v.values()) == -4 and sum(i*x for i, x in v.items()) == 0
assert all(filtered(a, v, i) >= 0 for i in range(-34, 18))
print("compact witness", min(v), max(v), "mass -4, moment 0")
