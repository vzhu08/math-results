"""Exact interlacing checks and separate floating-point quadrature diagnostics."""
from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import cos, pi
from random import Random


def prod(seq):
    p = 1
    for t in seq:
        p *= t
    return p


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def interlace(t):
    """Use the unit circle parametrization z=(1+it)/(1-it) with t rational."""
    m = len(t)//2
    assert len(t) == 2*m and t == sorted(set(t))
    g = [1+s*s for s in t]
    z = [((1-s*s)/q, 2*s/q) for s,q in zip(t,g)]
    constants = []
    masses = []
    moments = []
    for parity in (0, 1):
        c = (1, 0)
        mass = 0
        moment = [[0, 0] for _ in range(m)]
        for j in range(parity, 2*m, 2):
            c = mul(c,z[j])
            # Divide every weight by the common radical sqrt(prod(g)).
            mu = g[j]**(m-1)/(2**(2*m-1)*prod(abs(s-t[j]) for s in t if s != t[j]))
            cross2 = prod(4*(s-t[j])**2/(g[j]*g[k]) for k,s in enumerate(t)
                          if k%2 != parity)
            mass += mu*cross2
            power = (1, 0)
            for row in moment:
                row[0] += mu*power[0]
                row[1] += mu*power[1]
                power = mul(power,z[j])
        constants.append(c)
        masses.append(mass)
        moments.append(moment)
    assert moments[0] == moments[1]
    assert masses[0] == masses[1] > 0
    assert masses[0]**2 * prod(g) == sum((u-v)**2 for u,v in zip(*constants))


def variation(delta, alpha):
    """Compute each cardinal mean on the uniform half-step grid."""
    m = len(delta)
    n = m//2
    assert m == 2*n+1 and max(map(abs,delta)) <= alpha < .5
    x = [exp(2j*pi*(j+d)/m) for j,d in enumerate(delta)]
    y = [exp(2j*pi*(j+.5)/m) for j in range(m)]
    w = []
    for j,u in enumerate(x):
        others = x[:j]+x[j+1:]
        den = prod(u-v for v in others)
        w.append(sum((u/z)**n * prod(z-v for v in others) for z in y)/(m*den))
    err = max(abs(sum(a*u**k for a,u in zip(w,x))-(k==0)) for k in range(-n,n+1))
    assert err < 2e-7
    scaled = sum(map(abs,w))*cos(pi*alpha)
    assert scaled <= cos(pi*sum(delta)/m)+1e-9
    return scaled


def run():
    rng = Random(26)
    for m in range(1,10):
        for _ in range(4):
            interlace([F(a,17) for a in sorted(rng.sample(range(-60,81),2*m))])
    print('36 exact rational interlacing examples passed')
    cases = 0
    for a in (0.,.2,.25,.4,.48,.499):
        for m in (1,3,5,7,9,11,17,33):
            grids = [[rng.uniform(-a,a) for _ in range(m)] for _ in range(4)]
            if 1 < m <= 11 and a > 0:
                grids.extend([[a,*d] for d in product((a,-a),repeat=m-1)])
            for d in grids:
                variation(d,a)
                cases += 1
    print(cases,'floating-point quadrature checks passed')
    for n in (1,2,3,5,10,16):
        target = cos(pi/(2*(2*n+1)))
        errors = []
        for eta in (1e-3,1e-4,1e-5):
            a = .5-eta
            scaled = variation([a]*(n+1)+[-a]*n, a)
            errors.append(abs(scaled-target))
        assert errors[-1] < 1e-4 and errors[-1] < errors[0]
        print('M =',2*n+1,'scaled variation',round(scaled,7),
              'limit',round(target,7))


if __name__ == '__main__':
    run()
