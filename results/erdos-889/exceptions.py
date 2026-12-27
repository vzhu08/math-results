"""Check the small cases for the two prime divisor maxima.

Run python -B exceptions.py. Each trial division retains the full
prime-power component. Above 330 only the written proof applies.
"""


def components(m):
    for p in range(2, m+1):
        if m % p:
            continue
        power = 1
        while m % p == 0:
            power *= p
            m //= p
        yield p, power


def exceptions():
    lower, capital = [], []
    for n in range(1, 331):
        # For k >= 18, two distinct components would exceed n+k
        # in product, since (k+1)^2 > 330+k.
        counts = [[sum(v[i] > k for v in components(n+k))
                   for k in range(1, 18)] for i in (0, 1)]
        if max(counts[0]) == 1:
            lower.append(n)
        if max(counts[1]) == 1:
            capital.append(n)
    return lower, capital


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the proof checks")
    lower, capital = exceptions()
    assert lower == [1, 2, 3, 4, 6, 7, 8, 10, 12, 15, 16, 18, 22, 24,
                     26, 30, 36, 42, 46, 48, 60, 70, 78, 80, 96, 120,
                     190, 222, 330]
    assert capital == [1, 2, 3, 4, 6, 7, 8, 12, 15, 16, 24, 30, 48, 80]
    print("Lowercase up to 330:", lower)
    print("Capital up to 330:", capital)
