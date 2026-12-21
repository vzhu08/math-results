# The last decrease for random signed sums

Version 1 · December 20, 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

Give each of the integers $1,\ldots,n$ an independent random sign.
Multiply the probability that the sum is zero by the standard deviation
of the sum. Does this quantity increase strictly from $n=16$ onward,
at indices where the total weight is even?

**Yes.** The [proof of Theorem 1](paper.pdf#page=2) gives all three
exceptions among positive admissible indices. The decreases occur from
3 to 4, from 8 to 11 and from 15 to 16. All other steps are strict
increases. This answers [TheoremDB P2538](https://theoremdb.org/statements/P2538/).

The proof compares the central parts of two Fourier integrals using
the distribution of squared weights. After rescaling, the fourth powers
give an explicit gain. An exponential bound on the two tails makes the
gain decisive from 224 onward. The remaining comparisons use integers.
We believe the [effective threshold proof](../../PRIOR-WORK.md#the-last-decrease-for-random-signed-sums)
is new, with moderate confidence.

## How much weight can we add?

Start with positive integer weights $a_1,\ldots,a_n$ of even total
from a Roth–Szekeres sequence. The assumptions include the distance
condition (2) in the [paper](paper.pdf#page=3). Append one more
independent sign with positive even weight $b$.

For all sufficiently large $n$, a single cutoff separates improvement
from decline. Define $S=\sum a_i^2$, $u_i=a_i^2/S$,
$V=\sum u_i^2$, $W=\sum u_i^3$ and $\delta=\max u_i$.
The standardized probability increases below the cutoff and decreases
above it. The critical weight is $\sqrt{S\rho_n}$, with

$$
\rho_n=2V+4W-\frac{10}{3}V^2+O(\delta^3).
$$

For $a_i=i$ this weight is $\sqrt{6/5}\,(n+8/7)+O(1/n)$.
For regularly varying weights of index $s>0$ under the same hypotheses,
the increase of the interpolating integral $B_n$ in (1) is asymptotic to
$\sqrt{2/\pi}(2s+1)^2/(4(4s+1)n^2)$. This implies eventual strict
increase along admissible indices for the primes and for positive
nonconstant integer-valued polynomials whose values on all integers
have greatest common divisor one. We believe the [crossing and gain law](../../PRIOR-WORK.md#the-cutoff-for-an-additional-weight)
are new, with moderate confidence.

## Infinitely many reversals

Linear growth bounds alone leave room for sudden jumps.
[Theorem 6](paper.pdf#page=5) constructs a strictly increasing
Roth–Szekeres sequence with $k\le a_k\le6k$. The standardized
probability has infinitely many strict increases and infinitely many
strict decreases, even between consecutive integers that are both
admissible. We believe the [sparse-jump example](../../PRIOR-WORK.md#sparse-jumps-in-the-weights)
is new, with moderate confidence.

## Verification

From this directory, using Python 3.7 or later and the pinned Lean
toolchain, run

```console
python -B check.py
lake build Check
```

The [script](check.py) verifies the finite part of Theorem 1. It gives
the three decreases, 104 increases from 16 through 224, and checks the
endpoint of the tail bound. Separately it illustrates the cutoff at
$n=32,64,128,224$, with largest improving even weights 36, 70, 140
and 246.

The pinned Comparator verified only [AstraLive.quartic_gain](AstraLive/Solution.lean),
the explicit rational inequality for real $n\ge4$ used in Lemma 2.
The [build check](Check.lean) uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It reports only
`propext`, `Classical.choice` and `Quot.sound`. The Fourier
argument, exact finite comparisons, single crossing and both applications
are outside Lean.

Vincent Zhu directed the research. OpenAI Codex agents developed the
arguments, prepared the paper and checks, and reviewed the proofs.
The paper has not been peer reviewed.
