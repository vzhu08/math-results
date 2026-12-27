"""Small local examples. Timings include exact integer replay. No I/O beyond stdout."""
from statistics import median
from time import perf_counter

from allocate import assess
from certificate import encode
from grid import formula
from balanced import balanced
from localize import family


def run(n, base, L, E):
    times = []
    for _ in range(3):
        start = perf_counter()
        terms, q = family(n, base, L, E)
        D, factors, e = encode(n, terms)
        times.append(perf_counter()-start)
    large = max(e[:n]) / q**(2*n-2)
    small = e[n]*q**4
    tiny = max(e[n+1:], default=0)*q**4*base**(2*E)
    print(n, base, L, E, len(terms), D.bit_length(),
          "%.4g %.4g %.4g %.2f" % (large, small, tiny, 1000*median(times)))


def illustration():
    print("n radix L E length Dbits normalized-squared-main last tiny ms")
    for n in (5, 8, 11):
        for base in (2, 3, 6):
            run(n, base, 6, 12)
    print("q global-D local-D global-normalized-error2 local-normalized-error2")
    for q in (2**15, 2**16, 2**20):
        D, _, e = encode(8, formula(8, 4, q, True))
        d, _, local = encode(8, balanced(8, q)[0])
        print(q, D, d, sum(e[8:])*q**4, sum(local[8:])*q**4)
    print("n=5 radix=2 tail-length Dbits cost observed/scale")
    for tail in ([8, 0], [8]*400, [8]*5000):
        bits = [16]*5 + tail
        D, _, t2 = assess(5, 2, bits)
        S = sum(2**x for x in tail)
        Z = max(S**6, (2**16)**2*S**4)
        print(len(tail), D.bit_length(), "%.5g %.5g" %
              (float(t2)**0.5, float(Z*t2**3)**(1/6)))


if __name__ == "__main__":
    illustration()
