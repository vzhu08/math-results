# Sharp joint bounds for proximal gradient descent

Vincent Zhu (research direction) · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](check.py) · [Prior work](../../PRIOR-WORK.md#proximal-gradient-descent)

How much objective error can remain when the last step returns a specified
subgradient norm? The worst objective error and the worst residual occur
on different examples. The paper determines the entire upper boundary.
One family of quadratics on a half-line attains it.

## Result

Let $F=f+h$ attain its minimum on Euclidean space. Assume $f$ has
$L$-Lipschitz gradient and strong convexity parameter $0\le\mu<L$, and
$h$ is proper, closed and convex. Take any prescribed positive steps
$t_i\le 1/L$ and any horizon $n\ge1$. Let $R$ bound the initial distance
to a minimizer. Write $E_i=F(x_i)-\min F$ and let $g$ be the final norm of
the subgradient returned by proximal optimality, evaluated with the new smooth
gradient. An arbitrary subgradient at the final point can be much larger.

Write $B=\prod_i(1-\mu t_i)^{-1}$ and $S=(B-1)/\mu$, with $S=\sum_i t_i$
at zero curvature. Theorem 1 gives the three sharp bounds

$$
E_n\le\frac{R^2}{2S(1+B)},\qquad g\le\frac{R}{S},\qquad
g^2\le\frac{2E_0}{S(1+B)}.
$$

The last estimate assumes finite initial error. At step $1/L$ these give
the three starred entries of [Taylor, Hendrickx and Glineur, Table 2](https://arxiv.org/pdf/1705.04398v4#page=17).
Corollary 3 gives the maximum gap at each $g$ between zero and $R/S$.
For example, at zero curvature it equals $g(R-Sg)$. The largest attainable
residual then forces the final point to minimize the objective.

We believe the joint variable-step estimate and sharp upper boundary are
new. See the [dated comparison](../../PRIOR-WORK.md#proximal-gradient-descent)
for the known special cases.

## Evidence

The article gives a written proof. Run `python -B check.py` here with
Python 3.7 or later. The standard-library script checks 460 examples with
rational arithmetic, including endpoint projections and varying steps.
These checks illustrate attainment. The general argument uses a Bregman
divergence, a weighted induction and a terminal square.

OpenAI Codex agents identified the question, developed and reviewed the
arguments, checked examples and drafted the paper under Vincent Zhu’s
research direction. The AI reviews are separate from peer review.

## Scalar Lean theorem

[Lean source](lean/submission/AstraLive/Solution.lean) proves
`ProximalGradient.variableStepScalarBounds`. The hypotheses include
Lemma 2 and the terminal strong convexity estimate. The conclusion is
the joint inequality, the decrease inequality and all three upper bounds
in Theorem 1. The proof does not assume contraction at the first step.
The flag `finite0` controls use of the initial gap. The analytic hypotheses,
the sharp examples and Corollary 3 remain written proofs.

The pinned Lake Comparator checked the statement and transitive axioms
on Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The challenge contains a statement placeholder. The proof is in the
submission. To replay the submission alone in that Mathlib environment,
run `lake env lean lean/submission/AstraLive/Solution.lean` from this
directory with the project dependencies available.
