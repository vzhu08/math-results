"""Interval certificate for the initial range of TheoremDB P2540."""

def check():
    N = 8000
    scale = 10**23
    lower = [scale] + [0]*N
    # Descending order multiplies by 1+z^k/k using each coefficient once.
    for k in range(1, N+1):
        for j in range(N, k-1, -1):
            lower[j] += lower[j-k]//k
    # One rounding unit per coefficient at each step, propagated through
    # factors of total mass at most N+1.
    error = N*(N+1)
    prev = g = 0
    last = 0
    for n, value in enumerate(lower):
        diff = value - prev
        if diff > error:
            last = n
        elif diff >= -error and n >= 30:
            raise AssertionError(("unresolved", n))
        # (1-z)Q = (1+z)G. Each difference has error at most error.
        g = diff - g
        if n*n*(abs(g)+(n+1)*error) >= 5*scale:
            raise AssertionError(("coefficient bound", n))
        prev = value
    if last != 30:
        raise AssertionError(("last increase", last))
    print("Strict increase at 30, strict decreases at 31 through", N)
    print("For all tested n the bound n^2 |g_n| < 5 holds.")


if __name__ == "__main__":
    check()
