# Removing weights from uniform recurrence of linear operators

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

[Full Lean criterion](AstraLive/Full.lean) · [Ratio test](AstraLive/Criterion.lean) · [Build instructions](#verification)

[Question 3.13 of Li, Ruan and Yang](https://arxiv.org/pdf/2612.05347v1#page=16)
asks which complex sequences $w$ have the following property. Whenever
$w_nT^nx$ returns to every neighborhood of $x$ with bounded gaps, so
does $T^nx$. The question ranges over continuous linear operators on
all Hausdorff complex topological vector spaces.

## One shift suffices

It suffices to check the backward shift on sequences of pairs of
complex numbers. One coordinate tracks the scale of an orbit and the
second detects a missed neighborhood. Eliminating the shift gives a
tree of finite systems of real linear inequalities. Removal holds
exactly when this tree has no infinite branch. The general test can
require infinitely many steps.

For eventually nonzero weights with $w_{n+1}/w_n$ tending to a complex
number $c$, removal fails exactly when $c$ is nonzero, its modulus
differs from one and $|w_n|/|c|^n$ tends to one.

| Weights | Can the weights be removed? |
| --- | --- |
| $2^n$ | No. Multiplication by one half gives a counterexample. |
| $(n+1)2^n$ | Yes. Only zero can satisfy weighted uniform recurrence. |
| Arbitrary changes to unit weights at the squares | Yes. There are long intervals of unchanged weights with bounded gaps between their starts. |

We believe the characterization and the ratio test are new. See the
[prior-work comparison](../../PRIOR-WORK.md#removing-weights-from-uniform-recurrence).

## Verification

The [Hausdorff criterion](AstraLive/Full.lean) applies to every continuous
linear operator on a Hausdorff complex topological vector space. It
equates universal removal with the absence of a [profile obstruction](AstraLive/Defs.lean).
The [shift criterion](AstraLive/Solution.lean) gives the same test on one
sequence space. The proof requires neither a norm nor local convexity.

- [The detector](AstraLive/Full.lean) uses a [homogeneous function](AstraLive/Normalize.lean)
  to turn a failure of recurrence into a sequence of pairs. Lean uses a
  different normalization from the preprint. The [area integral](AstraLive/Moment.lean)
  scales by $c|c|^2$. The map $u\mapsto u|u|^{-2/3}$, set to zero at
  zero, restores homogeneity of degree one.
- [Elimination](AstraLive/Tests.lean) expresses each finite level by
  Boolean combinations of polynomial sign conditions with rational
  coefficients in the real and imaginary parts of the weights. The
  criterion still quantifies over all levels.
- [Compact multipliers](AstraLive/Remove.lean) give removal when each
  neighborhood receives visits with bounded gaps after scaling by a
  scalar from a fixed compact set avoiding zero. The same file treats
  weights that are zero or in a fixed closed annulus on arbitrarily
  long intervals whose starting points have bounded gaps for each length.
- [The ratio classification](AstraLive/Criterion.lean) includes the case
  $c=0$, when removal holds. When removal fails, a scalar operator on
  the complex line already witnesses the failure.

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get $(sed -n 's/^import \(Mathlib\.[a-zA-Z0-9_.]*\).*/\1/p' AstraLive/*.lean | sort -u)
lake build Check
~~~

[Check.lean](Check.lean) prints all nineteen declarations and their
axioms. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The [first preprint](paper.pdf) describes the seven declarations available
when it appeared. The expanded project includes the general Hausdorff
argument, elimination, compact multipliers and the ratio classification.

Vincent Zhu directed the research. OpenAI Codex developed the proofs,
wrote the paper and formalized the results. Separate Codex sessions
reviewed the arguments. This preprint has not been peer reviewed.
