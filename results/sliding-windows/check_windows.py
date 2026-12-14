"""Exact excursion identities and endpoint inequalities for UNIVERSAL.md."""

from fractions import Fraction


def words(q, first, steps):
    if not steps:
        yield (first,), 1
        return
    for nxt, prob in enumerate(q[first]):
        if prob:
            for rest, wt in words(q, nxt, steps-1):
                yield (first,)+rest, prob*wt


def test(q, pi, n):
    m = len(q)
    den = sum(q[0])
    assert all(sum(row) == den for row in q)
    assert all(pi[i]*q[i][j] == pi[j]*q[j][i] for i in range(m) for j in range(m))

    def value(s):
        return sum((i+1)*s.count(i)**2 for i in range(m)) + 3*s.count(0)*s.count(1)

    scale = den**(2*n-1)
    paths = 0
    for v in range(m):
        avg = sq = direct = permuted = terminal = 0
        for w, wt in words(q, v, 2*n-1):
            paths += 1
            f = value(w[:n])
            avg += wt*f
            sq += wt*f*f
            visits = [i for i in range(n+1) if w[i] == v]
            for a, b in zip(visits, visits[1:]):
                other = w[:a]+w[b:n+b-a]
                direct += wt*(f-value(other))**2
            if len(visits) >= 2:
                l = visits[1]
                permuted += wt*(len(visits)-1)*(f-value(w[l:l+n]))**2
            s = visits[-1]
            if s < n:
                r = n-s
                # The past comes from a second independent path from v.
                # The already sampled suffix after time n is not used.
                for rev, st in words(q, v, r-1):
                    assert value(w[:s]+rev) == value(rev[::-1]+w[1:s+1])
                    terminal += Fraction(wt*st*(f-value(w[:s]+rev))**2, den**(r-1))
        assert direct == permuted
        assert sq*scale-avg**2 <= scale*(direct+terminal)
        # Compute the same terminal comparison on a stationary past and future.
        past = 0
        for i in range(m):
            for w, wt in words(q, i, 2*n-1):
                if w[n-1] != v:
                    continue
                r = n-max(j for j in range(n+1) if w[n-1+j] == v)
                if r:
                    past += pi[i]*wt*(value(w[n-1:2*n-1])-value(w[n-r:2*n-r]))**2
        assert past == pi[v]*terminal
    return paths


if __name__ == "__main__":
    cases = [
        ([[4, 1], [3, 2]], [3, 1], 5),
        ([[3, 1, 0], [1, 1, 2], [0, 2, 2]], [1, 1, 1], 4),
        ([[0, 2, 2], [4, 0, 0], [4, 0, 0]], [2, 1, 1], 5),
        ([[0, 0, 3, 1], [0, 0, 1, 3], [3, 1, 0, 0], [1, 3, 0, 0]],
         [1, 1, 1, 1], 4),
    ]
    print("endpoint path counts", [test(*case) for case in cases])
    assert Fraction(1, 760) < (Fraction(2, 3)-Fraction(1, 20)*(
        Fraction(32, 3)+Fraction(257, 152)))**2
