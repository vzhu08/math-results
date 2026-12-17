# Surjectivity onto the plane for ReLU networks with one hidden layer

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Network construction](network.py)

**Yes.** [Myrisiotis's Open Problem 1](https://arxiv.org/pdf/2612.24241#page=11)
asks whether deciding surjectivity of a rational ReLU network from
$\mathbb R^n$ onto $\mathbb R^2$ with one hidden layer is $\Pi_2^{\mathsf P}$-complete
when $n$ varies. It is. Hardness already holds under all of these restrictions.

- Each hidden unit reads at most three input coordinates.
- Its weights and bias are integers of absolute value at most four.
- The two output coordinates use only coefficients $-1,0,1$ and zero bias.

## How the reduction works

A universal Boolean string selects a dyadic interval. Two branches of a
planar map must meet over that interval. Extra real inputs supply both a
Boolean assignment and the remainders in a binary expansion. One layer can
test all the local equations at once. A universal string with no existential
witness leaves a missing vertical interval of length $1/(4\cdot 2^m)$, where
$m$ is the number of universal bits. The paper gives the construction,
proves the converse by rounding, and works through a one-bit example.

We believe the hardness theorem with two outputs and one hidden layer is new.
The [comparison](../../PRIOR-WORK.md#surjectivity-onto-the-plane) credits
the scalar case, the general upper bound and the earlier planar construction.

## Checking the proof

[Definitions](AstraLive/Defs.lean) · [Coverage](AstraLive/Coverage.lean) · [Gap](AstraLive/Gap.lean) · [Equivalence](AstraLive/Solution.lean) · [Layer identities](AstraLive/Hinges.lean)

From this directory use Lean 4.36.0 and the [pinned Mathlib version](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Topology.Order.IntermediateValue Mathlib.Topology.Instances.Real.Lemmas Mathlib.Data.Fintype.Sum Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FunProp Mathlib.Tactic.GCongr
lake build Check
python -B network.py
~~~

- `Plane.reduction` proves that the real map in the paper is surjective
  exactly when every assignment of the universal bits extends to a
  satisfying assignment of the three-literal formula.
- `Plane.gap` proves the missing interval for every false formula. The
  second output is $2H$, as in the paper.
- [Check.lean](Check.lean) also reports the scalar hinge identities.
  Each declaration uses only `propext`, `Classical.choice` and `Quot.sound`.
- `network.py` implements the layer as sparse rows. Clauses are triples
  of signed one-based variable indices. The standard-library tests make
  1,652 exact comparisons and checks at the points where the branches meet.

The polynomial-time compilation, size analysis and complexity classification
are written arguments. The membership bound is Myrisiotis's Lemma 2.25.
The theorem allows biases and variable input dimension.

Vincent Zhu directed the research. OpenAI Codex developed the argument,
wrote the manuscript and code, and formalized the reduction. A separate
Codex session reviewed the mathematics. This preprint has not been peer reviewed.
