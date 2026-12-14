"""Check the rank and square-class bounds on exact Lucas terms (SymPy)."""
from collections import Counter
from math import gcd, lcm, prod

from sympy import factorint


def terms(p, q, n):
    u, v = [0, 1], [2, p]
    for _ in range(1, n):
        u.append(p * u[-1] - q * u[-2])
        v.append(p * v[-1] - q * v[-2])
    return u, v


def squarefree(x):
    return {int(q) for q, e in factorint(x).items() if e % 2}


def large(n):
    return {int(q) for q in factorint(n) if q >= 5}


def check(p, q, u, v, m, hist):
    def rank(r):
        return next(i for i in range(1, m + 1) if u[i] % r == 0)

    ds = squarefree(u[m])
    d = prod(ds)
    t = lcm(*(rank(r) for r in ds))
    assert m % t == 0 and t <= 2 * d and t * prod(large(t)) <= d * d
    assert m <= 12 * d * d
    if (p, q, m) != (2, -1, 7):
        assert all(i <= max(ds | {3}) for i in large(m)), (p, q, m, ds, t)
    if q == 1:
        assert m <= 8 * d * max(ds | {3})
    if d == 1:
        hist["squares"] += 1
        assert m <= 12
        return
    k = m // t
    hist["k>1" if k > 1 else "k=1"] += 1
    z, _ = terms(v[t], q ** t, k)
    for b in range(1, k + 1):
        if k % b == 0:
            assert z[b] * u[t] == u[b * t]
            assert all(k % r == 0 for r in squarefree(z[b]))
    targets = {}
    for r in large(k):
        assert u[t] % r == 0 and k % (r * r) != 0
        assert squarefree(z[r]) == {r}
        if t % r == 0:
            targets[r] = r
        elif (p, q, r) == (2, -1, 7):
            targets[r] = 239
        else:
            targets[r] = min(squarefree(u[r]))
        assert targets[r] >= r and t % targets[r] == 0
    assert len(set(targets.values())) == len(targets)
    e = k // prod(large(k))
    assert 36 % e == 0 and (abs(q) != 1 or e <= 4)
    if p % 2 and q % 2 and e % 9 == 0:
        assert t % 3 and e % 4 and u[3*t] % 3 == 0
        if e % 2 == 0:
            assert t == 5 and d >= 11
    if abs(q) == 1:
        assert m <= 4 * d * d
    if q == 1:
        assert len(targets) <= 1
    if targets:
        hist["large quotient"] += 1


if __name__ == "__main__":
    counts = Counter()
    for p in range(1, 26):
        for q in range(-31, 32):
            if q == 0 or p * p <= 4 * q or gcd(p, q) != 1:
                continue
            if abs(q) != 1 and (p * q) % 2 == 0:
                continue
            u, v = terms(p, q, 60)
            for m in range(1, 61):
                if u[m].bit_length() <= 50:
                    check(p, q, u, v, m, counts)
    u, v = terms(338, 1, 4)
    check(338, 1, u, v, 4, counts)
    u, v = terms(2, -1, 14)
    assert u[6] == 70 and u[7] == 169 and u[14] == 2 * 239 * 13**2
    assert all(u[j] % 239 for j in range(1, 14))
    for r in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for p in range(1, 41):
            if p % r:
                q = p * p * pow(4, -1, r) % r - r
                u, _ = terms(p, q, r*r)
                assert u[r] % r == 0
                assert (u[r*r] // u[r]) % (r*r) == r * pow(p * pow(2, -1, r), r-1, r)
                if r != 3:
                    assert u[r*r] % (r**3) == r*r
                counts["ramified"] += 1
    print(dict(counts))
