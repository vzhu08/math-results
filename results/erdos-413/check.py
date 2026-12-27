"""Short-gap tests for Erdős 413. Python 3. No external data."""

from collections import Counter

X = 200_000
spf = list(range(X + 1))
for p in range(2, X + 1):
    if p * p > X:
        break
    if spf[p] == p:
        for j in range(p * p, X + 1, p):
            if spf[j] == j:
                spf[j] = p


def factors(n):
    counts = Counter()
    while n > 1:
        counts[spf[n]] += 1
        n //= spf[n]
    return counts


def kind(n):
    p, e = next(iter(factors(n - 1).items()))
    if e > 1:
        a = (p - 1).bit_length() - 1
        assert p == 2**a + 1 and a & (a - 1) == 0
        assert spf[e] == e and e % 2
        return "first power"
    d = factors(n - 2)
    a = d.pop(2)
    if not d:
        return "pure two"
    (q, b), = d.items()
    if b == 1:
        return "ordinary"
    if q > 5 and b % 2 == 0:
        assert a % 2 == 0
        x = 2**(a // 2) * q**(b // 2)
        assert x * x == n - 2
        assert any(set(factors(x + i)) <= {3, 5} for i in [-1, 1])
    if b % 2 == 0:
        return "even exponent"
    if b == 3:
        assert a % 3
        return "cube"
    return "higher odd"


def census():
    odd, powers = [], []
    barrier, short = Counter(), Counter()
    high = 0
    for n in range(1, X + 1):
        high = max(high, n - 1 + len(factors(n - 1)))
        top = all(len(factors(n - i)) <= i for i in range(1, min(4, n)))
        if high <= n:
            assert top
        if not top:
            continue
        if n % 2:
            odd.append(n)
            assert high <= n
            continue
        if n > 2 and next(iter(factors(n - 1).values())) > 1 and high <= n:
            powers.append(n)
        if n > 290:
            label = kind(n)
            short[label] += 1
            if high <= n:
                barrier[label] += 1
    assert odd == [1, 3, 5, 9, 17, 33, 65, 129]
    assert 290 in powers
    print("odd", odd)
    print("proper first powers among even barriers", powers)
    print("three gaps above 290", dict(short))
    print("barriers above 290", dict(barrier))


if __name__ == "__main__":
    census()
