# Persistence of linear operators characterizes finite dimension

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Lean checks](Check.lean)

**Yes.** [Morales and Villavicencio's Conjecture 1](https://arxiv.org/pdf/2612.23589v1#page=8)
asks if the following are equivalent for a complex Banach space.

1. The space is finite-dimensional.
2. It admits a persistent bounded linear isomorphism.
3. It admits a strongly persistent bounded linear isomorphism.

Persistence asks every sufficiently close homeomorphism to track every
original orbit with a prescribed accuracy, uniformly over integer time.
Strong persistence requires this for every continuous family of
approximate orbits starting at the identity. In finite dimension the
dilation $2I$ has the stronger property.

## What happens in infinite dimension

Every linear isomorphism with shadowing admits arbitrarily close
homeomorphisms **without a single bounded two-sided orbit**. They cannot
track the fixed point zero. This works without separability. The
perturbation is uniformly small and can be nonlinear.

For a fixed $M>0$, let $C_M$ be the vectors whose orbits stay in the
closed ball of radius $M$ for all integer times. We can translate any
compact set by an arbitrarily small vector to miss $C_M$. The key is
to shadow $x_j=ajT^jb$ for small $a$ and $b$ in $C_M$. If every small
translate hit $C_M$, applying this to the endpoint error would force
$C_M$ to be compact and a compact difference set to contain a ball.
The paper then removes the countable union of these slices by a
homeomorphism moving every point arbitrarily little.

We believe the general exclusion and the perturbation theorem are new.
See the [comparison with earlier work](../../PRIOR-WORK.md#persistence-of-linear-operators).

## Checking the proof

Use Lean 4.36.0 and the [pinned Mathlib version](lakefile.toml) in this directory.

~~~sh
lake exe cache get Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.FunProp
lake build Check
~~~

- [`Escape.avoid`](AstraLive/Avoid.lean) proves the compact translation
  lemma from shadowing and infinite dimension, on the underlying real space.
- [`Escape.conjugate`](AstraLive/Conjugacy.lean) proves the perturbation
  conclusion given a small homeomorphism onto the complement of all
  bounded orbits. See [the exact assumptions](AstraLive/Defs.lean).
- Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
  The cover argument, Hilbert manifold results, persistence-to-shadowing
  input and finite-dimensional proof are written. The paper addresses
  existence and leaves the classification of individual operators aside.

Vincent Zhu directed the research. OpenAI Codex developed the proof,
wrote the paper and formalized the two steps. A separate Codex session
reviewed the mathematics. The preprint has not been peer reviewed.
