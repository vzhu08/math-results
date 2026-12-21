"""Integer certificate for the finite part of the connected star bound.

Python 3.7+. All transcendental estimates use rational enclosures.
"""
from fractions import Fraction

SCALE = 10**9
R = 10**4


def ceil_root(k, n, hi):
    lo = 0
    assert hi**n >= k
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if mid**n >= k:
            hi = mid
        else:
            lo = mid
    return hi


def series(y):
    return 2*sum(y**k/k for k in range(1, 28, 2))


def low_log(i):
    h = i.bit_length()-1
    v = h*series(Fraction(1, 3)) + series(Fraction(i-2**h, i+2**h))
    return int(SCALE*v)


def partitions(total, cap, slots):
    if total == 0:
        yield [1]*slots
    elif total <= cap*slots:
        for e in range(min(cap, total), 0, -1):
            for tail in partitions(total-e, e, slots-1):
                yield [e+1] + tail


def check():
    # L[j] <= SCALE*log(j) <= L[j]+2 for 1 <= j <= 555.
    L = [0] + [low_log(i) for i in range(1, 556)]
    lo = [0] + [(j+1)*L[j+1]//j - L[j]-2 for j in range(1, 256)]
    hi = [0] + [(j+1)*(L[j+1]+2)//j + 1 - L[j] for j in range(1, 256)]
    tested, triples, seqs = 0, 0, 0
    margin = 10**20
    assert 262**255 > 256**256
    for N in range(2, 256):
        # f/R bounds F(N) from above.
        f = ceil_root(R**N * (N+1)**(N+1), N, R*(N+7))-R*N
        for s in range(1, min(299, N*(N-1)//2)+1):
            tested += 1
            m, M = N+s, N-1+2*s
            t = R + ceil_root(R*R*s//2, 2, 13*R)
            if R*R*M > 6*f*t:
                continue
            # D = maximum degree minus one.
            for D in range((2*m-1)//(N+1), N):
                H = M-D
                U = min(D*M, D*D+H*H, (N-1)**2+(N-1)*s+2*s*s//N)
                A2 = 2*(m+M) + M*M + U
                # Goal minus upper bound, multiplied by 2*N^2*R^2.
                diff = (2*m**3-N*A2)*N*R**2
                diff += 2*f*min(0, R*(m**3-N*N*m)-N*N*H*t)
                if diff > 0:
                    continue
                triples += 1
                for tail in partitions(H, D, N):
                    d = [D+1]+tail
                    if sum(d[:2]) > m+1 or sum(d[:3]) > m+3:
                        continue
                    seqs += 1
                    cost = sum(j*(L[j]+2)+(j-1)*hi[j] for j in d)
                    cost += hi[D+1]+s*(hi[2]-2*lo[D+1])
                    target = m*((N+1)*L[N+1] + 2*N*(L[m]-L[N]-2))
                    assert target > N*cost, (N, s, d)
                    margin = min(margin, (target-N*cost)//N)
    print(tested, "pairs,", triples, "residual triples,", seqs, "partitions")
    print("Strict margin in the partition test at least", margin, "/", SCALE)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()
