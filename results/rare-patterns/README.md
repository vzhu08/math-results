# Two passes detect Poisson limits of sparse polynomials

**Vincent Zhu** · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Verification](#verification) · [Prior work](../../PRIOR-WORK.md#poisson-limits-of-sparse-polynomials)

Sample the vertices in a hypergraph independently and count the edges
fully sampled. Can the count look Poisson even if its expected value
diverges? Yes. At sampling probability $1/n$, a star with $n^4$ leaves
adds $n^2$ to the expectation, yet contributes with probability at most
$1/n$. It can be added to any example on separate vertices.

## A second moment test in every degree

[Bhattacharya, Mukherjee and Mukherjee](https://sites.stat.columbia.edu/sumitm/bernoulli_quad.pdf#page=7)
characterized Poisson convergence for sparse Bernoulli quadratic forms in
**Corollary 1.4**. Their **Remark 1.3** anticipates an extension to
higher integer-valued homogeneous sums. Corollaries 2.1 and 2.2 of the
paper give that extension for nonnegative sums of every fixed degree.

* For a simple $r$-uniform hypergraph with common sampling probability
  $p$, keep an edge only if $p^{r-|S|}\deg(S)\le L$ for **every nonempty
  subset** $S$ of that edge. For graphs this is the original degree cutoff.
  Any one proper size of subset can be necessary in higher degree.
* At bounded expected count as $p$ tends to zero, a Poisson limit with
  parameter $\lambda$ is equivalent to the mean and variance of this
  truncated count both tending to $\lambda$, first in the sequence and
  then as $L$ grows. The paper specifies the upper and lower limits.
* For independent nonnegative integer inputs, retain monomials by the
  same conditional extension test on their positive inputs, allowing
  different probabilities. With bounded expected number of active
  monomials and largest activation probability tending to zero, clip the
  inputs and positive integer coefficients at $L$ as well. The same
  two moments suffice and are necessary. Signed kernels are outside the claim.

## No bound on the original mean

Theorem 1.1 works without this mean bound. On a first pass keep an
entry when, given its activation, the expected **increase** in the
number of active earlier retained entries is at most one. On a fresh
pass apply the rule only to the rejects. The order may be chosen
arbitrarily in advance on each pass. For fixed support size the scans
use boundedly many arithmetic and dictionary operations per entry.

As the largest activation probability tends to zero, Poisson convergence
to a fixed parameter holds exactly when the following conditions hold.

1. The first retained count of active entries has the desired limiting mean.
2. Its sum of off-diagonal covariances tends to zero.
3. The second retained count has vanishing mean.
4. The expected number of first-pass hits with integer value greater
   than one tends to zero.

The fourth check allows arbitrary positive integer values determined by
the local inputs on a hit. The converse is quantitative. For bounded
targets, take the sum of the four errors (absolute value in the first),
capped at one. Add the sum of squared first-pass hit probabilities.
The result is comparable, up to constant factors, to count total
variation plus that same sum of squares. Example 2.4 shows why the
sum of squares matters.

The proof uses a weighted bound for the tails of the first pass.
Later passes are used in the proof to recover moments from above,
while the probability of no hits recovers the mean from below.

## Local constraints and the zero event

Theorems 3.1 and 3.2 allow simultaneous Bernoulli requirements and
membership in a subgroup on independent uniform finite abelian group
inputs. This includes coincidences of colors and homogeneous linear
systems from a fixed list of templates. Supports have bounded size
and each coordinate set of that size admits boundedly many projections
of the input events. The quantitative bound has additional terms for
the group restrictions. The qualitative test includes fixed alphabets.
All lines through zero in a growing field show that the projection
condition cannot simply be removed.

For unweighted entries with bounded total mean and largest hit
probability tending to zero, Theorem 3.4 detects independent Poisson
approximation of the whole labeled vector from the single probability
of no hits. The proof conditions on a suitable number of frequently
used inputs. For Bernoulli products alone the field error has the order
of the sum of squared hit probabilities plus the minimum, over sublists,
of deleted intensity plus retained off-diagonal covariance.

The earlier [monochromatic-edge theorem](../monochromatic-poisson/README.md)
gave a two-pass equivalence with bounded total intensity and a
zero-event criterion for uniform colorings. We believe the higher-degree
truncated test, the two-sided comparison without a mean bound and the
extension to simultaneous constraints are new.
[Scope and earlier work](../../PRIOR-WORK.md#poisson-limits-of-sparse-polynomials).

## Verification

The [Lean proof of Corollary 2.1](truncation/README.md) verifies the
bounded-mean test in both directions for real cutoffs. The bound is
on the expected number of hits. Convergence means convergence of
every point probability of the marked count. Run `lake build Check`
in `truncation` to check the five declarations.

Corollary 2.2, the two-pass theorem, quantitative bounds, subgroup
constraints and labeled approximation have written proofs. The paper
has not been peer reviewed. The finite weighted-tail estimate (8.1) is proved in
[Lean](AstraLive/Solution.lean). It holds for every signed sequence
through any finite index and every nonnegative parameter.
Run the following in this directory.

```console
lake build Check
python -B check.py
```

Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
reports only propext, Classical.choice and Quot.sound for
`RarePatterns.weighted_tail`. [Exact checks](check.py) cover 11,325
event pairs, 1,200 projections, 384 passes, 500 signed recurrences and
45 choices of parameters in the codegree examples.

Vincent Zhu directed the research. OpenAI Codex agents developed the
arguments, checked the proofs and prepared the text, code and Lean proofs.
