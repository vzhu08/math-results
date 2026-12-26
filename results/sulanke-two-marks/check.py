"""Finite checks for marked ballot words in dimension two. Standard Python."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial

def comb(n, k):
    return 0 if n < k else factorial(n) // factorial(k) // factorial(n-k)

flip = str.maketrans('UD', 'DU')

def dyck(n, w='', height=0):
    if len(w) == 2*n:
        yield w
    else:
        if len(w) + height < 2*n:
            yield from dyck(n, w+'U', height+1)
        if height:
            yield from dyck(n, w+'D', height-1)

def canon(w, short):
    # Cut after the first least partial sum. The final D may be marked.
    h = least = end = 0
    for i, c in enumerate(w):
        if short and c == '*':
            continue
        h += 1 if c == 'U' else -1
        if h < least:
            least, end = h, i+1
    assert h == -1
    if short:
        while w[end % len(w)] == '*':
            end += 1
    end %= len(w)
    return w[end:] + w[:end]

def forward(x):
    return canon(x.translate(flip), True)

def inverse(y):
    return canon(y.translate(flip), False)

def dd(w):
    return sum(u == v == 'D' for u, v in zip(w, w[1:]))

def test(n):
    images = set()
    for p in dyck(n):
        w = p+'D'
        k = p.count('DU')
        for a, b in combinations((i for i, c in enumerate(w) if c == 'D'), 2):
            x = w[:a]+'*'+w[a+1:b]+'*'+w[b+1:]
            y = forward(x)
            assert inverse(y) == x
            assert (k, y) not in images
            images.add((k, y))
    count = len(images)
    assert count == comb(n+1, 2) * comb(2*n, n) // (n+1)
    for q in dyck(n-1):
        w = q+'D'
        j = q.count('DU')
        hist = Counter()
        for a, b in combinations_with_replacement(range(len(w)), 2):
            y = w[:a+1]+'*'+w[a+1:b+1]+'*'+w[b+1:]
            h = sum(w[t:t+2] == 'DD' for t in {a, b})
            assert h == dd(w) - dd(y)
            hist[h] += 1
            images.remove((j+h, y))
            assert forward(inverse(y)) == y
        for h in range(3):
            assert hist[h] == comb(n-1-j, h) * comb(n+j+1, 2-h)
    assert not images
    print(n, count)

if __name__ == '__main__':
    for size in range(1, 10):
        test(size)
