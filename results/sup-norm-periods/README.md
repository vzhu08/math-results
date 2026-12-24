# Stretching finite abelian orbits in the sup norm

**Vincent Zhu** · Research direction · Version 1 · 24 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#stretching-finite-abelian-orbits) · [Verification](#verification)

## Results

Theorem 1 gives a proposed proof of Lemmens, Scheutzow and Sparrow's stretching conjecture. If a finite subset of real $n$-space admits a transitive abelian group of sup-norm isometries, assign each point a vector with entries in $\{-1,1\}^n$. Moving each point by its assigned vector times any positive $\varepsilon$ increases every nonzero pairwise distance by exactly $2\varepsilon$.

Corollary 2 gives the sharp $2^n$ bound in Nussbaum's conjecture. Every periodic point of a sup-norm nonexpansive self-map of a subset of real $n$-space has least period at most $2^n$. Cycling the binary vertices and extending coordinatewise attains the bound.

## Proof and context

The proof minimizes over configurations whose signed distance witnesses are inherited from the original orbit. Two distance-profile perturbations give complete bipartite components among the tight triangles. A coordinate order and both diagonals of a group parallelogram give consistent signs for the original points. The [earlier reduction](../ternary-periods/REAL.md) gives context for this approach.

## Verification

OpenAI Codex developed the argument and drafted the manuscript under Vincent Zhu's research direction. Separate AI sessions reviewed the written argument. The [Lean supplement](lean/README.md) verifies the period bound, sharpness in each dimension, the separating-sign statement for finite abelian labels, and the uniform stretching conclusion for transitive abelian actions. Its [verification file](lean/Check.lean) lists the exact declarations. The written manuscript has no independent human review.
