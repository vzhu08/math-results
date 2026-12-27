"""Unconditional modular test for the small multipliers in prime chains."""


def check_core(bound, expected):
    """Check each (prime, vertex count, deletion depth) in the paper."""
    modulus, vertices, depth = 1, {0}, 0
    multipliers = range(2, bound + 1, 2)
    for p, size, steps in expected:
        if not (p > 2 and modulus % p and all(p % j for j in range(2, p))):
            raise ValueError(p)
        vertices = {x for v in vertices for x in range(v, modulus * p, modulus)
                    if x % p}
        modulus *= p
        rounds = 0
        while True:
            sources, targets, labels = set(), set(), set()
            for x in vertices:
                for m in multipliers:
                    y = (m * x + 1) % modulus
                    if y in vertices:
                        sources.add(x)
                        targets.add(y)
                        labels.add(m)
            if len(sources) == len(targets) == len(vertices):
                break
            vertices = sources & targets
            rounds += 1
        depth += rounds
        if (len(vertices), rounds) != (size, steps):
            raise ArithmeticError((bound, p, len(vertices), rounds))
        print(bound, p, size, rounds, depth, sorted(labels), flush=True)
    if labels != {2}:
        raise ArithmeticError((bound, labels))
    return depth


def check_exit():
    """Check the power orbits and the possible departures from -1."""
    primes = (3, 5, 11, 13, 19, 59, 163, 211)
    for p in primes:
        if not all(p % j for j in range(2, p)):
            raise ValueError(p)
        if {pow(2, j, p) for j in range(p - 1)} != set(range(1, p)):
            raise ArithmeticError(p)

    states = {1}
    for step in range(6):
        choices = range(4 if step == 0 else 2, 11, 2)
        states = {m * w - 1 for w in states for m in choices
                  if all((m * w - 1) % p for p in primes)}
        print(step + 1, sorted(states), flush=True)
    if states:
        raise ArithmeticError(states)


if __name__ == "__main__":
    check_exit()
    small = ((3, 2, 0), (5, 5, 2), (7, 21, 2), (11, 73, 13),
             (13, 194, 17), (17, 216, 19), (19, 36, 17))
    large = ((3, 2, 0), (5, 5, 2), (7, 22, 2), (11, 122, 10),
             (13, 883, 13), (17, 7085, 44), (19, 36317, 118),
             (23, 635, 707), (31, 11253, 102), (41, 235872, 56))
    if check_core(6, small) != 70 or check_core(8, large) != 1054:
        raise ArithmeticError("Unexpected deletion depth")
