"""Rational constants in the Levi and gluing estimates, using coarse bounds."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use Python without -O.")

# B has |det B| = 1/8. Its Frobenius norm bounds the largest singular value.
assert 2*Q(1, 4) + Q(1, 16) == Q(3, 4)**2
assert Q(1, 8)/Q(3, 4) == Q(1, 6)
K = 10**6  # Lower bound only.

# Divide the low-d determinant by K*s^3. Use x^2/s <= 1, v^2/s <= 1/2.
dmax = Q(1, 40)
bracket = 2*(1-dmax) - 4*dmax - 16*dmax/2
assert 2*bracket >= 3
assert (1+4)*2 + 16*Q(1, 2) <= 20  # |det Hess P| / s^2
det_lower = 2*bracket - Q(20, K)
trace_upper = 1 + 4*Q(1, 2) + Q(3, K)
assert det_lower > 2 and trace_upper < 4
assert det_lower / trace_upper / 36 >= Q(1, 72) > Q(1, K)

# Independently bound trace M. When v^2 >= 1/16 use s^2 >= 4*x^2.
assert 3-4*Q(5, 8) == Q(1, 2)
assert 4*Q(1, 16)*4*K > 4
assert 2*Q(5, 8)-1-2*Q(1, 16) == Q(1, 8)
assert K*Q(1, 8)**2 > 4

# For high d use |x| <= 7 sqrt(P), |v| <= 5 sqrt(P).
assert 7**2 > 40 and 5**2 > 1+40//2
assert 7*(2+40) + 2*40*5 <= 1300
assert max(2+40+4*40, 2*40)+4*7*5 <= 500
R = K*dmax  # R=KP is at least this large.
assert R == 25000
assert 1300**2 < R**5 and 500+1300**2 < R**4
# log(2 exp(1-g) g R^14) <= 2+15R - R^2/2, decreasing here.
assert R > 15 and 2+15*R < R**2/2
assert (1-R**(-20))*K/8 > 3*R**(-3)

# For the central formula |u| < delta. The Levi determinant divided by f^2
# is >= 2-20 delta^2. Check gaps uniformly on strips of width 1/100.
delta = Q(1, 1000)
assert 2-20*delta**2 > 0
# The end expression is >= 2/e^2 > 2/9. The ratio uses exp(2x-4x^2)
# for x=|Re t|, with an added error in the exponent at most 2 delta.
seam = Q(1, 100)
assert 2*(1-2*delta) > 1+Q(9, 2)*seam  # exp(-a) >= 1-a
a = 4*(1-seam)**2 - 2*(1-seam) - 2*delta
assert a > 0
assert 2*(1+delta**2)/(1+a+a*a/2) < 1-Q(9, 2)*seam
print("Both curvature regimes and both uniform gluing gaps passed.")
