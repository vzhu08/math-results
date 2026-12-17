# The numerical radius of the zero-mean ideal of a subdiagonal algebra

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

[Pokhriyal, Question 6.6](https://arxiv.org/pdf/2612.25008#page=10)
has an affirmative answer. Let $J=A\cap\ker E$ in a semifinite
subdiagonal algebra with its trace-preserving expectation. Assume the
trace is semifinite on the diagonal. Let $k$ be the first positive length
at which all products in $J$ vanish, or infinity if none exists.

The supremum of the numerical radii of contractions in $J$ is
$\cos(\pi/(k+1))$, with value one for infinite $k$. This includes
type II algebras. For $J\ne0$, Pokhriyal's Theorem A now gives the sharp
Bohr bound $1/(1+2\cos(\pi/(k+1)))$.

## Why both cases work

- For $2\le k<\infty$, projections onto the successive ranges of the
  ideal powers belong to the diagonal in a finite-trace corner.
  The resulting blocks contain a shift of length $k$ that attains the bound.
- For infinite $k$, a uniform numerical-radius gap would force a common
  power to vanish. The key estimate applies to **any** two-sided ideal of
  an algebra with factorization. If some $m$th power is nonzero, the norms
  of $m$th powers of contractions in the ideal have supremum one.

Finite-trace corners preserve each fixed nonzero product for all
sufficiently large compressions. The proof imposes no dimension bound
on these corners. It gives a supremum at infinite index.

We believe the unrestricted formula under the stated trace hypotheses
is new. See the [comparison](../../PRIOR-WORK.md#numerical-radius-of-subdiagonal-algebras)
for the role of factorization and the earlier finite-dimensional case.

## Verification

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Analysis.Normed.Module.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Algebra.Star.BigOperators Mathlib.Algebra.BigOperators.Ring.Finset
lake build Check
~~~

- [Subdiag.chain_shift](AstraLive/Shift.lean) checks the partial isometry,
  orbit and exact nilpotency index given orthogonal copies of one support.
- [Subdiag.power_vanishes](AstraLive/Solution.lean) checks the scaling
  obstruction assuming the intertwining relation, energy identity and
  uniform power bound. Complex Hilbert spaces may be viewed as real
  normed spaces for this step.

[Check.lean](Check.lean) reports only `propext`, `Classical.choice` and
`Quot.sound`. The corner reduction, production of the algebraic data,
numerical-radius estimates and use of cited theorems are written.

Vincent Zhu directed the research. OpenAI Codex developed the argument,
wrote the paper and formalized the two steps. A separate Codex session
reviewed the argument. The paper has not been peer reviewed.
