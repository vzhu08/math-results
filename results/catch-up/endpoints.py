"""Exact small endpoints for Large openings and winning extensions in Catch-Up."""
from functools import lru_cache


@lru_cache(None)
def value(s, d):
    if not s:
        return -d
    return max((1 if x < d else -1)
               * value(s[:i] + s[i+1:], abs(x - d))
               for i, x in enumerate(s))


def endpoint(n, b):
    assert 3 <= b <= n
    return value(tuple(x for x in range(2, n+1) if x != b), b - 1)


def check():
    # m=b-1 <= 6 and h=N-m satisfy sqrt(5)*h <= N-2 only at N<=9.
    for n in range(3, 10):
        for b in range(3, min(7, n) + 1):
            if (n - 2)**2 >= 5*(n - b + 1)**2:
                margin = endpoint(n, b)
                print('N', n, 'b', b, 'margin', margin)
                assert margin >= 0
    special = [endpoint(n, n-2) for n in range(5, 10)]
    print('Third-largest replies, N=5,...,9', special)
    assert special == [-1, 1, 0, 0, 1]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions to run the checks.')
    check()
