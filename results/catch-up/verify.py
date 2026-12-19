"""Exact whole-turn checks for the Catch-Up extension and paired examples.

Run with Python 3.7+ and assertions enabled. No third-party packages.
"""
from functools import lru_cache
from itertools import product


def margins(coins, deficits):
    """Minimax on legal complete turns, indexed by a mask and a deficit."""
    n = len(coins)
    assert len(set(coins)) == n and all(x > 0 for x in coins)
    total, largest = [0], [0]
    for mask in range(1, 1 << n):
        x = coins[mask.bit_length() - 1]
        rest = mask ^ (1 << (mask.bit_length() - 1))
        total.append(x + total[rest])
        largest.append(max(x, largest[rest]))

    @lru_cache(None)
    def value(mask, d):
        if d >= total[mask]:
            return total[mask] - d
        if d == 0:
            return max(-value(mask ^ (1 << i), x)
                       for i, x in enumerate(coins) if mask & (1 << i))
        best = -d - total[mask]
        take = mask
        while take:
            s = total[take]
            # The biggest member can go last precisely in this case.
            if s - largest[take] < d <= s:
                best = max(best, -value(mask ^ take, s - d))
            take = (take - 1) & mask
        return best

    answers = [value((1 << n) - 1, d) for d in deficits]
    value.cache_clear()
    return answers


WEIGHTS = ((2, 0), (2, 2), (2, 3), (4, 5), (4, 7), (4, 10), (6, 6))


def tail(t, s):
    return tuple(a*t + b*s for a, b in WEIGHTS)


def raw(t, s, d):
    """Advantage in coins taken from the tail, before deducting d."""
    if d < 2*s:
        return -s
    if d < 5*s:
        return s
    if d < 2*t - 7*s:
        return 3*s
    if d < 2*t - 6*s:
        return 5*s
    if d <= 2*t - s:
        return 7*s
    return 11*s


def check_thresholds():
    """Normalize s to 1 and write p=t/s. Classify A*p+B for p >= 7."""
    signs = set()
    leaves = set()
    for w in product((-1, 0, 1), repeat=len(WEIGHTS)):
        a, b = (sum(i*j for i, j in zip(w, col)) for col in zip(*WEIGHTS))
        signs.add((a, b))
        if 0 not in w:
            leaves.add((a, b))
    assert len(signs) == 409
    for a, b in signs:
        if a == 0:
            assert b <= 12
        elif a == 2:
            assert b >= -9
        elif a < 0:
            assert 7*a + b < 0
        else:
            assert a > 2 and 7*a + b > 14
    # The order of all leaves is fixed since half-differences are signed sums.
    assert all((0, b) in leaves for b in (-1, 1, 3, 5, 7, 11))


def verify():
    check_thresholds()
    cases = 0
    for t in range(56, 88, 2):
        s = 8
        values = margins(tail(t, s), range(2*t))
        for d, v in enumerate(values):
            assert v + d == raw(t, s, d), (t, s, d, v)
            cases += 1
    print('Signed-sum forms 409, grid positions', cases)
    print('Doubled base ray', margins(tail(14, 2), range(28)))
    small = (1, 2, 3, 7) + tail(7, 1)
    assert margins(small, [0]) == [2]
    for q in range(4, 8):
        pairs = (5*q, 6*q - 1, 7*q, 8*q - 1, 9*q)
        k = tuple(x for a in pairs for x in (a, a+1))
        result, = margins(k, [1])
        assert result == -2, (q, result)
        print('Five pairs, q =', q, 'margin', result)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions to run the checks.')
    verify()
