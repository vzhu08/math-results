"""Degree bound for the Kauers operator. Run with assertions enabled."""
from flint import nmod_mat

from compare import terms


def minor():
    p = 65521
    assert all(p % k for k in range(2, 256))
    size = 25*65-1
    data = [b % p for b in terms(size+24)]

    def row(n):
        powers = [pow(n, k, p) for k in range(65)]
        entries = [data[n+j]*v % p for j in range(25) for v in powers]
        del entries[1*65+64]
        return entries

    return nmod_mat([row(n) for n in range(1, size+1)], p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    value = int(minor().det())
    print("Determinant modulo 65521", value)
    assert value == 12092
