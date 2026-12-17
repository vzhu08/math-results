# Strict improvement for binary propelinear subgroup codes

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](check.py)

This paper answers two questions of Bailera, Crnković and Švob.

- **[Conjecture 5.5](https://arxiv.org/pdf/2612.24104#page=17).**
  Binary propelinear subgroup codes strictly improve on binary
  constant-dimension codes for every $n\ge4$, $2\le k\le n$ and $2\le d\le 2k$.
- **[Problem 8.3](https://arxiv.org/pdf/2612.24104#page=33).**
  The exact support-overlap identity below gives the requested application
  to the conjecture. The problem offers a second application concerning
  numerical gains at length six. We do not estimate that entire gain.

## Why permutations help

A codeword is a subgroup of binary translations and coordinate permutations.
Each vector in its support carries a unique permutation label. For codewords
$C,D$ let $S$ be the intersection of their supports. At a common vector
$x$, write the labels as $\pi_x,\sigma_x$. Then

$$
|S|=|C\cap D|\cdot|\{\pi_x^{-1}\sigma_x:x\in S\}|.
$$

Each relative permutation occurs equally often. Thus the supports can
even coincide while the subgroups meet only in the identity.

For $r=\lceil d/2\rceil$ and $r\le m\le\min(k,n-k)$, the construction
keeps every original translation codeword and adds at least

$$
\left\lfloor\frac{\binom n2}{m}\right\rfloor
A_2(n-m,d,k)\left(2^{k(m-r+1)}-1\right)
$$

new codewords. In the remaining range the subspace optimum is one.
Starting with a four-coordinate block from the source, we construct
two full-order subgroups with trivial intersection in every length
$n\ge4$, then pass to the required subgroup orders.

We believe the comparison for all triples and the quantitative
augmentation are new. The [prior-work comparison](../../PRIOR-WORK.md#binary-propelinear-subgroup-codes)
credits the related public work on asymptotic growth.

## Verification

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Data.Set.Card Mathlib.GroupTheory.GroupAction.Basic Mathlib.GroupTheory.Sylow Mathlib.Tactic.Group
lake build Check
python -B check.py
~~~

[Orbit.lean](AstraLive/Orbit.lean) proves `Propelinear.support_formula`
for arbitrary finite group actions with injective orbit maps at the given point.
[Solution.lean](AstraLive/Solution.lean) proves
`Propelinear.cross_bound`, `Propelinear.augment` and `Propelinear.descend`.
These check the disjoint permutation image bound, the union criterion
and subgroup descent. [Check.lean](Check.lean) reports only
`propext`, `Classical.choice` and `Quot.sound`.

The matching, rank and alternating path constructions are written.
The Python program independently checks lengths 4–12 for the regular pair,
75,229 rank maps and 645,516 pairs across six parameter choices.

Vincent Zhu directed the research. OpenAI Codex developed the proof,
wrote the paper and checks, and formalized the four statements.
A separate Codex session reviewed the argument. The preprint has not
been peer reviewed.
