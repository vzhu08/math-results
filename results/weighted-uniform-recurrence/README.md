# Removing weights from uniform recurrence of linear operators

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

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

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Topology.Compactness.Compact Mathlib.Tactic.FunProp Mathlib.Analysis.Normed.Module.HahnBanach Mathlib.Tactic.Linarith Mathlib.Topology.Metrizable.Basic
lake build Check
~~~

[Check.lean](Check.lean) prints the seven verified declarations and their
axioms. Only `propext`, `Classical.choice` and `Quot.sound` occur.

- [Compactness](AstraLive/Compact.lean) and [profiles](AstraLive/Profiles.lean)
  pass from separate finite tests to a single sequence.
- [Detectors](AstraLive/Detector.lean) implement the metric-space
  construction from a normalized homogeneous function.
- [The main proofs](AstraLive/Solution.lean) check the shift criterion,
  reduction using detectors and removal on complex normed spaces.

The proof for arbitrary Hausdorff spaces uses an integral to produce the
first homogeneous function. This step, real variable elimination, the
compact annulus argument and the ratio test have written proofs.

Vincent Zhu directed the research. OpenAI Codex developed the proofs,
wrote the paper and formalized seven statements. Separate Codex sessions
reviewed the arguments. This preprint has not been peer reviewed.
