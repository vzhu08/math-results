"""Small examples for the least admissible multiplier between runs of twos."""

from math import gcd


def primes_through(n):
    for p in range(3, n + 1, 2):
        if all(p % d for d in range(2, p) if d * d <= p):
            yield p


def powers(p, r):
    return {pow(2, i, p) for i in range(r + 1)}


def endpoints(p, r, m):
    """Test the two runs at an odd prime, using y = q + 1."""
    left = set(range(p)) - powers(p, r)
    right = set(range(p)) - {pow(z, p - 2, p) for z in powers(p, r)}
    return any((m * (y - 1) + 2) % p in right for y in left)


def direct(p, r, m):
    """Propagate all initially allowed seeds through the affine maps."""
    alive = set(range(1, p))
    for a in [2] * r + [m] + [2] * r:
        alive = {(a * x + 1) % p for x in alive} - {0}
    return bool(alive)


def least(r):
    """Search only m = 2 (mod 2Q). The existence proof ensures termination."""
    primes = list(primes_through(2 * r + 2))
    modulus = 2
    for p in primes:
        if p <= r + 2 and len(powers(p, p - 2)) == p - 1:
            modulus *= p
    bad = 1
    for j in range(1, r + 2):
        bad *= 2**j - 1
    m = 2 + modulus
    while True:
        # For p > 2r + 2 a failure is possible only if p | m and
        # the order of 2 is at most r + 1. This gcd covers all such p.
        if gcd(m, bad) == 1 and all(endpoints(p, r, m) for p in primes):
            return m
        m += modulus


def main():
    count = 0
    for p in primes_through(53):
        for r in range(1, 13):
            for m in range(4, 130, 2):
                if direct(p, r, m) != endpoints(p, r, m):
                    raise ArithmeticError((p, r, m))
                count += 1
    print("Local checks:", count)
    for r in range(1, 33):
        m = least(r)
        if r <= 9:
            # Check minimality independently, allowing every even m > 2.
            # Any odd prime larger than the trial m and 2r + 2 is harmless.
            for a in range(4, m + 1, 2):
                ok = all(direct(p, r, a) for p in primes_through(max(a, 2 * r + 2)))
                if ok != (a == m):
                    raise ArithmeticError((r, a, m))
        print(r, m)


if __name__ == "__main__":
    main()
