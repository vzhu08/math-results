"""Exact checks for the nonreal recurrence, norm and arc matrices."""

from math import gcd


def identities():
    # Work in Z[beta], where beta^2 = A beta - B, and clear denominators.
    total = zeros = special = 0
    for b in range(2, 49):
        for a in range(-13, 14):
            d = 4 * b - a * a
            if d <= 0 or a * a % b == 0:
                continue

            def mul(v, w):
                x, y = v
                r, t = w
                return x*r - b*y*t, x*t + y*r + a*y*t

            for p, q in [(1, 1), (1, -1), (2, -3), (5, 1), (1, a), (2, a)]:
                h = 4 * (q*q - a*p*q + b*p*p)
                u, v = q, a*q-b*p
                alpha, beta = (a, -1), (0, 1)
                pa, pb = (1, 0), (1, 0)
                an, bn = alpha, beta
                for n in range(1, 36):
                    total += 1
                    zeros += int(u == 0)
                    special += int(0 < abs(u)**3 <= b**n)
                    x = abs(2*v-a*u)
                    assert x*x + d*u*u == h * b**n
                    # (1+z)(1-z^k) - s(1-z^(k+1)), times P B beta^(k+1)
                    # where k=n-1. At this step an and bn are nth powers.
                    lhs = tuple(p*b*a*(j-i) - q*a*(l-r)
                                for i, j, l, r in zip(pa, pb, bn, an))
                    assert lhs == (a*a*u, -2*a*u)
                    if x and u:
                        e = gcd(x, u)
                        xx, uu = x//e, abs(u)//e
                        g = gcd(xx**2, d * uu**2)
                        m, r = xx**2//g, d * uu**2//g
                        assert d % g == 0 and gcd(m, r) == 1
                        assert (m+r)*g*e**2 == h * b**n
                    pa, pb = an, bn
                    an, bn = mul(an, alpha), mul(bn, beta)
                    u, v = v, a*v-b*u
    return total, zeros, special


def interpolation(d):
    # Exhibit a nonzero minor modulo a prime in the substituted coefficient map.
    from math import comb

    mod = 1000003
    k = 3*d+1
    basis = {}
    for i in range(d+1):
        for j in range(d+1-i):
            row = [0] * ((3*d+1)*(d+1))
            for a in range(2*i+j+1):
                for b in range(j+1):
                    for c in range(d-j+1):
                        idx = d-i+a+c+k*(b+c)
                        row[idx] += (-1)**(b+c)*comb(2*i+j, a)*comb(j,b)*comb(d-j,c)
            for h, v in basis.items():
                f = row[h]*pow(v[h], -1, mod) % mod
                row = [(x-f*y) % mod for x, y in zip(row, v)]
            pivot = next(h for h, x in enumerate(row) if x % mod)
            basis[pivot] = row
    assert len(basis) == (d+1)*(d+2)//2
    return len(basis)


if __name__ == "__main__":
    print("norm and arc checks, zero terms, nonzero small terms", identities())
    print("ranks", [interpolation(d) for d in range(1, 11)])
