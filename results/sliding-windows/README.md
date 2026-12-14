# Spectral gaps of sliding occupation counts

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the proofs, prior-work comparison,
arithmetic and numerical checks, and Lean formalization. These
are proposed written proofs, with two separate Lean lemmas.

Take a stationary trajectory of an irreducible reversible chain
$P$ on $m\ge2$ states. Let $K_t$ record the number of visits to
each state in the $n$ positions starting at time $t$.
The conditional law of $K_1$ given $K_0$ defines a reversible
transition matrix $\widetilde P_n$. The observed process itself
can have memory. Write $\gamma$ for the right spectral gap of
$P$, and use gap 1 on a singleton.

## A comparison uniform in the chain and the window

We prove the [universal bound](UNIVERSAL.md)

$$
\mathrm{Gap}(\widetilde P_n)\ge\frac{\gamma}{20mn}.
$$

The denominator improves $1080mn$ in
[Xiang and Zhang, Theorem 1.2](https://arxiv.org/pdf/2609.27836v3#page=5).
A function that changes little under a shift cannot substantially
alter the endpoint law when we weight paths by its square.
This gives a way to average the excursion estimates over
starting states. A separate martingale argument controls short
windows. We believe [the improved comparison](../../PRIOR-WORK.md#uniform-window-gaps)
is new.

The exact infimum of $n\,\mathrm{Gap}(\widetilde P_n)/\gamma$
over all such kernels and windows remains open for $m\ge3$.
There are two different limiting regimes.

## Fixed transition matrix

For a fixed kernel other than deterministic two-state alternation,

$$
\lim_{n\to\infty} n\,\mathrm{Gap}(\widetilde P_n)
 =\frac{1-\lambda_2(P)}{1+\lambda_2(P)}.
$$

In fact [all fixed low eigenvalues](SPECTRUM.md) converge to
the Gaussian spectrum obtained by taking sums of these rates
over the nonconstant, nonalternating modes, with repetitions.
The [compactness argument](CLOSING.md) closes the path to a
cycle to control unlikely counts. The [expansions](EXPANSIONS.md)
give a correction of order $1/n$ to the rescaled gap which can
have either sign. These asymptotics need not be uniform in $P$.

## A rare block attached to one root

Give the root a very small probability of entering any of the
other $d=m-1$ states, keeping a fixed reversible killed block
on those states. Take the entrance rate to zero first and then
the window length to infinity. In [this order of limits](RARE.md)
the infimum of the normalized gap over all such blocks is
exactly $q_{m-2}$, where

$$
q_0=1/4,\qquad q_{r+1}=q_r(1-q_r).
$$

This matches the upper construction of Xiang and Zhang.
We also compute the infimum at a fixed limiting base gap.
The underlying [sharp stopped inequality](STOPPED.md) applies
even to nonreversible killed chains. Separating the minimum
number of rare runs needed for each count vector ensures the
spectral comparison covers functions missed by the first-order
expansion.

## Verification

For the arithmetic tests use Python 3.12. The numerical test
also uses NumPy 2.1.3 and SciPy 1.15.3.

```sh
python3 check_windows.py
python3 check_rare.py
python3 check_spectrum.py
```

- [Window identities](check_windows.py) check complete and
  terminal deletion on 1,024, 1,393, 64 and 512 paths.
- [Rare layers](check_rare.py) checks 35 Bellman evaluations
  and three families of short windows with 98, 189 and 308
  count vectors across their lengths. The highest order is four.
- [Numerical spectra](check_spectrum.py) uses dynamic programming
  for the stationary endpoint law and sparse eigensolvers.
  At window length 480 the two examples with second eigenvalue
  $1/2$ have rescaled errors near 0.445 and $-0.237$. The
  three lowest positive rescaled eigenvalues move closer to
  their limits in each longer sparse or periodic test.

For the formal lemmas use [Lean 4.36.0](lean-toolchain)
and the [pinned Mathlib](lakefile.toml).

```sh
lake update
sh check-lean.sh
```

The [script](check-lean.sh) exports two declarations from
[Window.lean](Window.lean) and replays the export.
Success gives exit code zero.

- `StoppedChain.potential` gives the nonlinear potential
  in the proof of the stopped inequality, assuming monotonicity
  on the interval and the stated positive-vector spectral test.
- `WindowEnergy.interval` proves the scalar interval inequality
  with constant $8/l^2$ in the short-window estimate. Summing
  over orthonormal coordinates gives the Hilbert space version.

The stochastic arguments and spectral limits are outside Lean.
The finite checks illustrate specific steps and do not establish
the asymptotic claims.
