# Four gradient queries in Nesterov’s fast gradient method

Vincent Zhu (research direction) · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Exact arithmetic](check.py) · [Lean lemma](lean/submission/AstraLive/Solution.lean)

## Sharp value and equality

[Yi Du, Section 1, Scope and Table 1](https://arxiv.org/pdf/2608.26719v1)
left the analytical values at horizons two through six open. For three
updates and four gradient queries the largest possible minimum squared gradient is
$(LR/C)^2$, with $C=4+a+b+ab$ for the two nonzero momentum coefficients
in equations (2)–(5). The normalized squared value is about 0.04272206369.
This holds in every positive dimension for convex differentiable functions
with $L$-Lipschitz gradient and initial distance at most $R$ to a minimizer.

A one-dimensional Huber function attains equality. Every extremizer has
four identical gradients equal to $L(x_0-x_*)/C$ and initial distance $R$. The same formula holds throughout the rectangle
$0.281\le a\le0.283$, $0.433\le b\le0.435$. It concerns the query points
$x_0$ through $x_3$. No result for the post-gradient points or the other
exceptional horizons is claimed.

## Evidence and reproduction

The proof weights smooth convex interpolation inequalities by a directed
flow with integer entries. The resulting matrix is affine in each momentum
separately, so positivity reduces to four rational corner checks. Run
`python -B check.py` in this directory with Python 3.7 or later. The script
prints the row sums and leading minors rounded down and checks the FGM
coefficient enclosures. The paper gives the full written argument.

The pinned Lake Comparator verified `Convex19.weighted_minimum` using
Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The lemma proves the minimum bound and equality conditions given the
weighted interpolation inequality, the row decomposition and the positive
semidefinite quadratic form with its kernel. These premises and the extremizer are
justified in the paper. Only the [challenge](lean/challenge/AstraLive/Challenge.lean) uses a statement placeholder. The submitted proof is complete for this conditional lemma.
In a project with the pinned Mathlib run
`lake env lean lean/submission/AstraLive/Solution.lean` from this directory.

OpenAI Codex agents identified the question, developed the proof, searched
for weights, reviewed the argument, drafted Lean and prepared the article
under Vincent Zhu’s research direction. The paper has not been peer reviewed.

## Prior work

[Comparison with Du and the horizon-two result](../../PRIOR-WORK.md#four-gradient-queries)

We believe the exact horizon-three value, equality classification and
extension to the momentum rectangle are new.
