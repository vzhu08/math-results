"""Two independent checks on the signed lens space comparison. Python 3.7+."""

from collections import Counter
from math import gcd


def inverse(p, m):
    # Inversion permutes the spin labels. Support the project's Python 3.7.
    a, b, u, v = p % m, m, 1, 0
    while b:
        h = a // b
        a, b, u, v = b, a - h * b, v, u - h * v
    assert a == 1
    return u % m


def multiplicities(q, p):
    # Work in Z[U]/(U^q - 1). Averaging over qth roots takes coefficient 0.
    # Invert four factors (1 - z U^a) through z^(2q-1).
    w = [[0] * q for _ in range(2 * q)]
    w[0][0] = 1
    for a in (1, -1, p, -p):
        for n in range(1, len(w)):
            for j in range(q):
                w[n][j] += w[n - 1][(j - a) % q]

    def coefficient(n, x):
        return w[n][x % q] + w[n][-x % q] if n >= 0 else 0

    x = (p - 1) // 2
    return tuple((coefficient(n, x) - coefficient(n - 1, x + 1),
                  coefficient(n, x + 1) - coefficient(n - 1, x))
                 for n in range(len(w)))


def invariant(q, p):
    """Keep only information proved recoverable in each channel."""
    channel = []
    for sign in (1, -1):
        a = (sign * p - 1) // 2 % q
        b = (sign * inverse(p, 2 * q) - 1) // 2 % q
        d = gcd(a, q)
        assert d == gcd(b, q)
        n = q // d
        if n in (1, 2, 15, 30):
            channel.append((d, ()))
            continue

        def orbit(t):
            t %= q
            return min(t, (q // 2 - t) % q) if n % 4 == 0 else t

        if orbit(a) == orbit(-b):
            channel.append((d, ()))
        else:
            channel.append((d, tuple(sorted((orbit(a), orbit(b))))))
    return tuple(channel)


def compare(f, limit):
    count = Counter()
    for q in range(1, limit + 1):
        seen = {}
        labels = {}
        for p in range(1, 2 * q, 2):
            if gcd(p, q) != 1:
                continue
            label = f(q, p)
            if f is multiplicities:
                assert all(x >= 0 and y >= 0 for x, y in label)
                assert f(q, -p) == tuple((y, x) for x, y in label)
            key = min(p, inverse(p, 2 * q))
            assert seen.setdefault(label, key) == key, (q, p, label)
            assert labels.setdefault(key, label) == label, (q, p, key)
            count["lifts"] += 1
        count["classes"] += len(seen)
    print(f.__name__, limit, count["lifts"], count["classes"])


if __name__ == "__main__":
    compare(multiplicities, 55)
    compare(invariant, 900)
