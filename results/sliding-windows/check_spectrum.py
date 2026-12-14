"""Numerical checks, using actual endpoint edge weights, with fixed seeds."""

import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh


def count_gap(p, pi, n, how_many):
    # The DP stores the first letter, next letter and counts so far.
    m = len(pi)
    p = np.array(p)
    assert np.allclose(p.sum(axis=1), 1)
    assert np.allclose(p.T*pi, (p.T*pi).T)
    adjacency = [[(j, float(t)) for j, t in enumerate(row) if t] for row in p]
    dp = {(i, i, (0,)*m): mass for i, mass in enumerate(pi)}
    for _ in range(n):
        new = {}
        for (i, j, k), value in dp.items():
            w = k[:j] + (k[j]+1,) + k[j+1:]
            for l, t in adjacency[j]:
                key = i, l, w
                new[key] = new.get(key, 0.) + value*t
        dp = new
    idx = {k: i for i, k in enumerate(sorted(set(k for _, _, k in dp)))}
    rows, cols, data = [], [], []
    for (i, j, k), value in dp.items():
        w = list(k)
        w[i] -= 1
        w[j] += 1
        rows.append(idx[k])
        cols.append(idx[tuple(w)])
        data.append(value)
    z = len(idx)
    w = coo_matrix((data, (rows, cols)), (z, z)).tocsr()
    mu = np.asarray(w.sum(axis=1)).ravel()
    assert np.min(mu) > 0 and abs(mu.sum()-1.) < 1e-11
    a = diags(1./np.sqrt(mu))
    s = a @ w @ a
    assert np.linalg.norm((s-s.T).data) < 1e-10
    v0 = np.random.default_rng(17).normal(size=z)
    lam, vec = eigsh((s+s.T)*0.5, k=how_many+1, which="LA", v0=v0, tol=1e-13)
    assert np.linalg.norm(s @ vec-vec*lam) < 1e-10
    assert abs(lam[-1]-1.) < 1e-10
    return n*(1.-lam[-2::-1])


def two_state():
    for t, p in [(0.5, 0.5), (0.5, 0.1), (-0.25, 0.4), (0., 0.3)]:
        mat = [[1-p*(1-t), p*(1-t)], [(1-p)*(1-t), 1-(1-p)*(1-t)]]
        r = (1-t)/(1+t)
        skew2 = (1-2*p)**2/(p*(1-p))
        c = 2*t/(1+t)**2 * (1-skew2*t/(1+t)**2)
        residuals = []
        for n in (120, 240, 480):
            a, b = count_gap(mat, [1-p, p], n, 2)
            assert abs(b-2*r) < 0.08
            residuals.append(float(n*(a-r)))
        print("binary", t, p, "coefficient", round(c, 8), "rescaled errors",
              np.round(residuals, 8))
        assert abs(residuals[-1]-c) < 0.025


def sparse():
    p = [[.7, .3, 0.], [.3, .4, .3], [0., .3, .7]]
    target = np.arange(1, 4)*(3/17)
    early = count_gap(p, [1/3]*3, 60, 3)
    got = count_gap(p, [1/3]*3, 120, 3)
    print("sparse", np.round(early, 8), np.round(got, 8))
    assert np.all(abs(got-target) < abs(early-target))
    assert max(abs(got-target)) < .08
    p = [[0., 0., .8, .2], [0., 0., .2, .8],
         [.8, .2, 0., 0.], [.2, .8, 0., 0.]]
    for n in (60, 61):
        target = np.arange(1, 4)/4
        early = count_gap(p, [.25]*4, n, 3)
        got = count_gap(p, [.25]*4, n+60, 3)
        print("period two", n, np.round(early, 8), np.round(got, 8))
        assert np.all(abs(got-target) < abs(early-target))
        assert max(abs(got-target)) < .08


if __name__ == "__main__":
    two_state()
    sparse()
