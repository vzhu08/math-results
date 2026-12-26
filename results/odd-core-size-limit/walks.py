"""Cross-check the two strip formulas against direct beta-set enumeration."""
from fractions import Fraction
from itertools import accumulate, product


def ideals(s):
    # A gap is missing from the two-generator semigroup.
    reachable = {0}
    gaps = []
    for i in range(1, s*s-1):
        if i-s in reachable or i-s-2 in reachable:
            reachable.add(i)
        else:
            gaps.append(i)
    chosen = set()

    def visit(j):
        if j == len(gaps):
            yield tuple(sorted(chosen))
            return
        i = gaps[j]
        yield from visit(j+1)
        if i-1 not in chosen and all(i-d < 0 or i-d in chosen for d in (s, s+2)):
            chosen.add(i)
            yield from visit(j+1)
            chosen.remove(i)
    return set(visit(0))


def strip(steps):
    s, d = len(steps), sum(steps)
    h0 = -2*((d-1)//4)-1
    labels = []
    for i, p in enumerate(accumulate(steps, initial=0)):
        h = h0+p
        assert h % 2 != i % 2 and abs(2*h-2*p+d) == 1
        sites = range(h, 0, -2) if h > 0 else range(h+2, 1, 2)
        col = [(s+1)*q-i-1 if q > 0 else s-i-(s+1)*q for q in sites]
        r = (h+1)//2
        assert len(col) == abs(r)
        assert sum(col) == (s+1)*r*r + (-1)**(i+1)*((s+1)//2)*r + ((s-1)//2-i)*abs(r)
        labels.extend(col)
    return tuple(sorted(labels))


def test(n):
    s = 2*n+1
    direct = ideals(s)
    assert len(direct) == 4**n
    sizes = []
    for steps in product((-1, 1), repeat=s):
        if sum(steps) < 0:
            continue
        b = strip(steps)
        direct.remove(b)
        rows = [x-i for i, x in enumerate(b)]
        assert all(x > 0 for x in rows) and len(set(rows)) == len(rows)
        assert sum(rows) == sum(b)-len(b)*(len(b)-1)//2
        sizes.append(sum(rows))
    assert not direct and len(sizes) == 4**n
    a = Fraction(sum(sizes), len(sizes))
    v = Fraction(sum(x*x for x in sizes), len(sizes))-a*a
    assert 32*a == 10*n**3+27*n**2+19*n
    assert 15360*v == 934*n**6+4687*n**5+9700*n**4+10505*n**3+6256*n**2+1518*n
    print(n, len(sizes), min(sizes), max(sizes), a, v)


if __name__ == "__main__":
    for n in range(1, 9):
        test(n)
