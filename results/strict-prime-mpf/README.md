# DP-completeness of strict primality for graph matrix products

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](check.py)

[Open Problem 1 of Bose et al.](https://arxiv.org/pdf/2612.22408#page=24)
asks whether Strict-Prime-MPF is DP-complete. **Yes**, even for connected
triangle-free graphs with exactly four distinct degrees, each twice an
odd prime and the smallest equal to 26.

## Two tests in a single graph

The factors are simple adjacency matrices and the product is ordinary
matrix multiplication. We build a graph $G$ from two independent instances
$X,Y$ of the fixed-point-free involution problem.

| Factorization available for $G$ | Necessary and sufficient condition |
| --- | --- |
| Some factor is a perfect matching | $X$ has a free involution |
| Neither factor is a perfect matching | $Y$ has a free involution |

Strict primality requires the first condition to hold and the second to
fail. Small fibers of sizes three and two distinguish the tests. A cycle
on twelve indices connects them. Choosing the degrees forces a single
factor to have constant degree one or two across the entire graph.

We believe the joint construction and the DP-completeness theorem are
new. Our [prior-work comparison](../../PRIOR-WORK.md#strict-primality-for-graph-matrix-products)
distinguishes the two separate hardness results in the source and
[the prescribed-factor question](../prescribed-factor/README.md) from this result.

## Verification

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Logic.Relation Mathlib.Data.Matrix.Mul
lake build Check
python -B check.py
~~~

The Lean project checks four statements under their explicit hypotheses.

- [Degree propagation](AstraLive/Degrees.lean) gives the common small
  factor and its constant degree.
- [Odd fibers](AstraLive/Odd.lean) and [even fibers](AstraLive/Solution.lean)
  give the two induced free automorphisms.
- [Twisting](AstraLive/Twist.lean) proves that permuting rows under a
  compatible involution yields two simple matrices with the desired product.

[Check.lean](Check.lean) lists the statements and their axioms. Only
`propext`, `Classical.choice` and `Quot.sound` occur.
The construction, the verification of the hypotheses and the complexity
reduction are written arguments. The Python checks exercise all four
cycle pairs of lengths five and six, with sample attachments on 12,531
to 14,226 vertices. They do not use full prime padding.

Vincent Zhu directed the research. OpenAI Codex developed the proof,
wrote the paper and tests and formalized the four lemmas. Separate
Codex sessions reviewed the reduction. This preprint has not been peer reviewed.
