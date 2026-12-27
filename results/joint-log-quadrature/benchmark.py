"""Reproduce the fixed-seed test from PrimeGrid thread 11067, message 180050.

Run under CPython 3.12 with mpmath 1.3.0. Add --quadrature for a second
evaluation on [1, 2]. No network access or sponsor code is required.
"""

from argparse import ArgumentParser
from random import Random

from mpmath import mp


def sample():
    # Keep binary64 endpoints, the nine preliminary draws and all reseeds.
    g = Random(13)
    g.seed(g.randint(3, 99))
    values = []
    for i in list(range(12, 21)) + list(range(4, 151)):
        g.seed(g.randint(3, 99))
        values.append(g.randint(int(1.01 * 10**i), int(9.99 * 10**i)))
    xs = values[9:]
    assert xs[:3] == [81770, 884591, 2905106]
    assert all(10**i < x < 10**(i+1) for i, x in enumerate(xs, 4))
    return xs


def references(x, check):
    # Normalize every count by x. No actual prime counts enter this test.
    a = mp.mpf("1.320323631693739147855624220029111556865246720569466826638896846")
    l, r = mp.log(x), mp.log(2*x)
    p = (mp.li(2*x) - mp.li(x)) / x
    q = p - 2/r + 1/l
    if check:
        for k, expected in enumerate((p, q), 1):
            value = mp.quad(lambda u: (l + mp.log(u))**(-k), [1, 2])
            assert abs(value / expected - 1) < mp.mpf("1e-60")

    def phi(y):
        return 1/y - 1/y**2 + mp.log(y)/y**3 - 1/(4*y*mp.sqrt(y))

    return l, p, a * (q + (phi(r) - phi(l))/x)


def rules(l):
    coef = mp.mpf(".75739")
    h = l + mp.mpf(".3863")
    return {
        "original": (l + mp.log("1.469465"), mp.mpf("4.0156") / mp.log(10)**2),
        "March21": (l + mp.log("1.465416"), coef),
        "Rev3.2": (l + mp.log("1.470"), coef),
        "short": (l + mp.mpf(".384"), coef),
        "corrected": (h - mp.mpf(".052")/h, coef),
    }


def statistics(errors):
    n = len(errors)
    mean = mp.fsum(errors)/n
    sd = mp.sqrt(mp.fsum((r-mean)**2 for r in errors)/(n-1))
    rms = mp.sqrt(mp.fsum(r**2 for r in errors)/n)
    return tuple(float(t * 10**6) for t in (sd, rms, mean))


def run(check):
    mp.dps = 75
    rows = [references(x, check) for x in sample()]
    print("All values in ppm. P and T each report sample SD, RMS, signed mean.")
    for series in [rows, rows[1:-1]]:
        scores = {}
        for name in rules(rows[0][0]):
            err = [[], []]
            for l, p, t in series:
                H, beta = rules(l)[name]
                err[0].append(p*H - 1)
                err[1].append(t*beta*H**2 - 1)
            scores[name] = [statistics(e) for e in err]
            print(len(series), name.ljust(10), " ".join(
                f"{v:10.5f}" for triple in scores[name] for v in triple))
        for k in (0, 1):
            for comp in ("original", "March21", "Rev3.2"):
                for stat in (0, 1):
                    assert scores["corrected"][k][stat] < scores[comp][k][stat]
                if comp != "March21":
                    assert scores["short"][k][0] < scores[comp][k][0]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--quadrature", action="store_true")
    run(parser.parse_args().quadrature)
