# Recovering graphex processes from sampled graphs

**Vincent Zhu** · Paper version 1, 19 December 2026 · Lean supplement, 21 December 2026

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Lean supplement](lean/README.md) · [Verification](#verification) · [Prior work](../../PRIOR-WORK.md#vertex-sampling-and-graphex-convergence)

Suppose we keep each vertex of a random graph independently with
probability $p$, then throw away every isolated vertex. Do the graphs
observed this way determine the original distribution? Yes, for
**every known $p>0$**. The input can have arbitrarily many vertices
and even infinite expected size, as long as each realization is
finite and has no isolates.

## One time suffices

[Theorem 1.1](paper.pdf#page=1) answers
[Borgs, Chayes, Cohn and Lovász, Remark 2.24](https://arxiv.org/pdf/1804.03277#page=15)
and [Janson, Problems 3.6–3.8](https://arxiv.org/pdf/1702.06389#page=10).
Convergence in distribution of the unlabelled graph at **one**
positive time is equivalent to graph process convergence. In the
graphex model, earlier windows are obtained by sampling the visible
vertices of a later graph. The result concerns a distribution at
one time, not learning that distribution from one draw. The
earlier theorem required uniformly bounded marginals.

## How much error can sampling hide?

For ordinary binomial thinning the unit first-moment logarithmic bound
was proved by [Jana, Polyanskiy and Wu, Lemma 4](https://proceedings.mlr.press/v125/jana20a/jana20a.pdf#page=7).
[Polyanskiy, Suresh and Wu, Proposition 9](https://arxiv.org/pdf/1702.05574#page=11)
gave the half-erasure transition for mass at zero. We allow intersecting
edges, arbitrary positive size moments and general fixed-order tests.

Write $r$ for the largest permitted edge size in a simple hypergraph,
with no isolated vertices. Singleton edges allow loops. The sampling
map is a homeomorphism onto a closed image in total variation
(Theorem 1.2). The proof exposes each undecided edge until the first
failure. Every full success certifies fresh vertices that will
survive the deletion step. This bounds the signed inverse over
a short sampling step. Composing such steps proves the theorem.

Theorem 2.2 gives the optimal exponential weight for a contractive
inverse. Theorems 3.2 and 4.1 give sharp error bounds.

* If both input vertex counts have bounded $a$th moment, $a>0$, the
  largest possible input error for sampled total variation at most
  $u$ has order $(\log(1/u))^{-a}$ as $u$ tends to zero, for fixed
  $0<p<1$. Without a moment bound the supremum is one.
* Every nonzero test supported on graphs of bounded order has
  a Lipschitz inverse estimate if $p^r>1/2$. None does if $p^r<1/2$.
  Exactly at equality its worst error has order
  $u(\log(1/u))^m$, where $m$ is the largest number of isolated
  single $r$-edge components on its support. Below the threshold
  a power estimate holds. Its optimal exponent remains open here.

## Recovering the missing time scale

[Janson, Problem 3.10](https://arxiv.org/pdf/1702.06389#page=11)
asks about observing graphs only at successive changes. For nonzero
deterministic graphexes the answer is yes. Convergence of the jump
sequence is equivalent to process convergence after deterministic
rescaling. [Theorem 5.1](paper.pdf#page=7) shows that even the separate
marginal laws at any common unbounded set of jump indices suffice.

Use the median time of the first edge as the time unit. From a single
late graph estimate the time by the reciprocal of the retention
probability making the sample empty half the time. Theorem 5.3
gives a simultaneous error bound over all later times and matches
the worst-case relative rate $t^{-1/2}$ by a clique example. The
proof combines independent time windows, a reverse martingale, a
bound on the derivative of the empty probability and a vertex cover
at the first jump.

Section 5.3 also gives negative answers to both converses in Janson's
Problem 3.12. The bipartite component from [BCCL Remark 2.30](https://arxiv.org/pdf/1804.03277#page=18) disappears
from fixed windows while its mass stays positive. The stretched cut
distance stays at least one half.

## Verification

The [Lean supplement](lean/README.md) of 21 December 2026 verifies
the one-time criterion for unlabelled graph laws satisfying the
sampling rule. Both the sequence and the specified limiting family
must obey this rule. For each positive time, the proof also controls
all invariant event probabilities uniformly. It does not construct
the graphex process or random labels, or derive the sampling rule
from a process construction.

The [inversion proof](lean/AstraLive/Solution.lean) verifies the
closed embedding in total variation in Theorem 1.2. Without a common
rank bound, sampling remains injective. If the samples converge to
the sample of a specified law, the inputs converge to that law exactly
when their maximum edge sizes are tight. The sharp damping estimate,
quantitative stability bounds and jump sequence results have written
proofs.

In the `lean` directory, run `lake build Check` and then
`lake env lean Check.lean` with Lean 4.36.0. The [ten declarations](lean/Check.lean)
and their axiom lists match the pinned Comparator checks. The
[proof guide](lean/README.md) gives the assumptions, exact statements
and dependency versions.

The paper remains at version 1 and has not been peer reviewed.
Run `python -B check.py` in the project directory.
The [exact arithmetic checks](check.py) cover 50,208 labelled input
hypergraphs at specified parameter values and 972 signed matching
coefficients. They test the finite identities and bounds.

We believe the general one-time criterion, the stability results and
the converse with time calibration are new. See the
[dated comparison](../../PRIOR-WORK.md#vertex-sampling-and-graphex-convergence).
Vincent Zhu provided research direction. OpenAI Codex agents developed
and checked the arguments and prepared the manuscript and code.
OpenAI GPT-6.3 Astra developed and reviewed the Lean proofs.
