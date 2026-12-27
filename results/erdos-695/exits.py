"""Check a finite lower bound on the cost of leaving a run of twos."""

from math import gcd


def primitive_primes():
    """Find all odd primes below 10000 for which 2 is a primitive root."""
    for p in range(3, 10000, 2):
        if any(p % k == 0 for k in range(2, min(101, p))):
            continue
        r = 2
        for j in range(1, p):
            if r == 1:
                if j == p - 1:
                    yield p
                break
            r = 2 * r % p


def exits():
    primes = list(primitive_primes())
    modulus = 1
    for p in primes:
        modulus *= p
    states = [(1, 1)]
    count = tested = 0
    for i in range(123):
        count += len(states)
        new = []
        for w, cost in states:
            # The first multiplier is not two. The cost charges 2a only for a >= 5.
            for a in range(2 if i == 0 else 1, 1 + max(4, 1023 // cost)):
                tested += 1
                z = 2 * a * w - 1
                if gcd(z, modulus) == 1:
                    new.append((z, cost * (a if a >= 5 else 1)))
        states = new
        print(i + 1, len(states), count, tested)
    totals = len(primes), count, tested, len(states)
    if totals != (470, 112813, 483732, 0):
        raise ArithmeticError(totals)


if __name__ == "__main__":
    exits()
