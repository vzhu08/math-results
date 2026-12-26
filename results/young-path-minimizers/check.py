"""Check the path shortlist, its code and the strict midpoint inequality."""
from collections import Counter, defaultdict
from itertools import accumulate, combinations, combinations_with_replacement


def weight(x):
    w = 1
    for n in Counter(x).values():
        w *= n + 1
    return w


def unique(x):
    pairs = {(0, 0)}
    for t, n in Counter(x).items():
        new = {(s + i, u + i*t) for s, u in pairs for i in range(n + 1)}
        if len(new) != len(pairs) * (n + 1):
            return False
        pairs = new
    return True


def below(x):
    # Counts by last height. The empty prefix has fictitious last height 0.
    dp = [1]
    for cap in x:
        dp.extend([0] * (cap + 1 - len(dp)))
        dp = list(accumulate(dp))
    return sum(dp)


def transpose(x, a):
    return tuple(sum(t >= j for t in x) for j in range(a, 0, -1))


def shortlist(k, a, s):
    """Generate all paths satisfying the two run bounds by prefix pruning."""
    if not 0 <= s <= k * a:
        return
    seen = set()
    stack = [((), 0, 0, 1, 1, 1, 1)]
    while stack:
        x, h, area, ew, nw, p, q = stack.pop()
        assert (p, q) not in seen
        seen.add((p, q))
        assert max(p, q) <= ew * nw <= (k + 1) * (a + 1) * (s + 1)**2
        n = k - len(x)
        if not n and h == a:
            assert area == s and ew == weight(x) and nw == weight(transpose(x, a))
            yield x
            continue
        e = x.count(h)
        f = h - (x[-1] if x else 0)
        re = ew // (e + 1) * (e + 2)
        rn = nw // (f + 1) * (f + 2)
        if n and re <= (k + 1) * (s + 1) and area + h + (n - 1) * a >= s:
            stack.append((x + (h,), h, area + h, re, nw, p + q, q))
        if h < a and rn <= (a + 1) * (s + 1) and area + n * (h + 1) <= s:
            stack.append((x, h + 1, area, ew, rn, p, p + q))


def optimal(xs, counts):
    best = min((counts[x] for x in xs), default=None)
    return {x for x in xs if counts[x] == best}


def check():
    pairs = paths = cases = ties = 0
    for k in range(9):
        for a in range(9):
            group = defaultdict(list)
            counts = {}
            for x in combinations_with_replacement(range(a + 1), k):
                counts[x] = below(x)
                group[sum(x)].append(x)
                paths += 1
                y = transpose(x, a)
                assert transpose(y, k) == x and below(y) == counts[x]
            if max(k, a) <= 5:
                for x in counts:
                    assert counts[x] == sum(
                        all(u <= v for u, v in zip(z, x)) for z in counts)
                for x, y in combinations(counts, 2):
                    tot = [u + v for u, v in zip(x, y)]
                    if any(t % 2 for t in tot):
                        continue
                    mid = tuple(t // 2 for t in tot)
                    assert counts[x] * counts[y] < counts[mid] ** 2
                    pairs += 1
            for s in range(k * a + 2):
                xs = group[s]
                ys = list(shortlist(k, a, s))
                assert set(ys) == {
                    x for x in xs if weight(x) <= (k + 1) * (s + 1)
                    and weight(transpose(x, a)) <= (a + 1) * (s + 1)}
                ans = optimal(xs, counts)
                assert ans == optimal(ys, counts)
                assert all(unique(x) and unique(transpose(x, a)) for x in ans)
                cases += 1
                ties += len(ans) > 1
    print("paths", paths, "cases", cases, "ties", ties, "strict pairs", pairs)


if __name__ == "__main__":
    check()
    k = a = 12
    s = 55
    xs = [x for x in combinations_with_replacement(range(a + 1), k) if sum(x) == s]
    ys = list(shortlist(k, a, s))
    counts = {x: below(x) for x in xs}
    ans = optimal(xs, counts)
    assert ans == optimal(ys, counts)
    zs = [x for x in ys if unique(x) and unique(transpose(x, a))]
    assert ans == optimal(zs, counts)
    print(k, a, s, "all", len(xs), "shortlist", len(ys), "unique", len(zs))
    for x in sorted(ans):
        print(counts[x], x)
