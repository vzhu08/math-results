# Equality in the finite strong FKG inequality

**Vincent Zhu** · Research direction · 24 December 2026 · Proof supplement 1

The [equality theorem](../EQUALITY.md#equality) classifies monotone
labelings of a finite Boolean product. Fix deterministic bits first, so
each remaining bias lies strictly between zero and one. The labels are
bottom, top and a finite family of mutually incomparable branches.
An occupied branch has positive probability.

[StrongFKG.finite_equality_classification](AstraLive/Solution.lean)
gives both directions of the criterion.

* Given two occupied branches, equality holds exactly when all other
  branches have mass zero and the two events obtained by adjoining the
  top to each chosen branch depend on disjoint sets of coordinates.
* With at most one occupied branch, equality holds exactly when the
  bottom or the top has mass zero.

The [gap](AstraLive/Gap.lean) subtracts the sum of pairwise branch
products from the product of the bottom and top masses.
The proof uses [edge colors](AstraLive/Edges.lean) and
[separation of witnesses](AstraLive/Separate.lean) to
[exclude a third occupied branch](AstraLive/NoThird.lean).
The [two-branch argument](AstraLive/TwoGap.lean) then identifies
equality through disjoint influences. The quantitative projection
estimate and the limiting statements remain written arguments.

## Verification

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).
From this directory run

~~~sh
lake exe cache get
lake build Check
~~~

[Check.lean](Check.lean) prints the statement and its dependencies on
propositional extensionality, classical choice and quotient soundness.
The pinned Comparator checked the theorem against the separate statement.
The exported proof also passed kernel replay.

Vincent Zhu directed the research. Codex prepared and reviewed the
formal statements and assembled the proof. GPT-6.3 Astra generated
component proofs and repairs. The [Apache 2.0 license](LICENSE)
covers this standalone proof package.
