"""Regenerate the A110128 b-file starting with the differential system."""
import hashlib
import sys
from itertools import permutations
from pathlib import Path

import sympy as S

from check import convert, system, t


def terms(nmax):
    # Solve each row of theta Y = M Y at the lowest available index.
    # The diagonal term has a pole and the system is upper triangular.
    _, matrix = system()
    size = nmax + 4
    series = [[0]*size for _ in range(6)]
    series[-1][0] = 1
    for j in reversed(range(5)):
        eq = [S.cancel(f) for f in matrix[j, :]]
        assert all(f == 0 for f in eq[:j])
        common = S.lcm([S.denom(f) for f in eq])
        d = list(map(int, convert(common)))
        p = [list(map(int, convert(S.cancel(common*f)))) for f in eq]
        assert d[0] == 0 and p[j][0] != 0
        for n in range(size):
            rhs = sum(d[k]*(n-k)*series[j][n-k]
                      for k in range(1, min(len(d), n+1)))
            for i in range(j, 6):
                rhs -= sum(p[i][k]*series[i][n-k]
                           for k in range(int(i == j), min(len(p[i]), n+1)))
            series[j][n], rem = divmod(rhs, p[j][0])
            assert not rem
    # 2t^3(1+t^2) B = h^2 I + m h J + m Ev
    h, m = (1+t)**2, 2*t**2*(1+t**2)
    polys = [list(map(int, convert(f))) for f in (h*h, m*h, m)]
    values = []
    for n in range(nmax+4):
        total = sum(c*series[j][n-k] for p, j in zip(polys, (0, 1, 3))
                    for k, c in enumerate(p) if k <= n)
        if n < 3:
            assert total == 0
            continue
        assert total % 2 == 0
        values.append(total//2 - (values[-2] if len(values) >= 2 else 0))
    return values


def main(path):
    raw = path.read_bytes()
    print("b-file SHA256", hashlib.sha256(raw).hexdigest())
    data = [tuple(map(int, ln.split())) for ln in raw.splitlines()
            if ln.strip() and not ln.startswith(b"#")]
    result = terms(600)
    assert data[:601] == list(enumerate(result))
    for n in range(10):
        count = sum(all(abs(p[j+2]-p[j]) != 2 for j in range(n-2))
                    for p in permutations(range(n)))
        assert count == result[n]
    print("Direct enumeration 0..9 and b-file 0..600 agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main(Path(sys.argv[1]))
