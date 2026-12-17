# Distance one in full Marcinkiewicz block spaces without concavity

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

[Araújo, Azevedo, Barbosa and Bezerra, Question 11.1](https://arxiv.org/pdf/2612.17760v1#page=38)
asks which nonconcave weights preserve the distance-one conclusion of
their Theorem 3.3. **All increasing, unbounded, sublinear weights do.**
The proof uses the original norm.

## Two exact criteria

Take a nondecreasing weight $\varphi$ starting with zero and one. Use
all block sequences for which the sum of norms on any $m$ coordinates
is bounded by a constant times $\varphi(m)$. The least such constant
is the norm. Fix arbitrary norm-one functionals on distinct selected
blocks, and let $D$ consist of vectors with absolutely summable evaluations.

| Property | Necessary and sufficient condition |
| --- | --- |
| Some unit vector has distance one from $D$ | The weight is unbounded. |
| The evaluations are weakly null | The ratios $\varphi(n)/n$ have infimum zero. |

Every subsequence is covered. When the ratios have infimum zero,
start with $S_0=0$ and $d_0=1$. Use

$$
d_n=\min\left(d_{n-1},\frac{\varphi(n)-S_{n-1}}{2}\right),
\qquad S_n=S_{n-1}+d_n.
$$

Every strict drop leaves a deficit of at most one. Infinitely many
drops supply finite sets arbitrarily far out with normalized mass
arbitrarily close to one. A constant sequence works in the remaining
case. This choice of coefficients allows functionals that do not
attain their norms.

We believe the explicit recursion and its application to Question 11.1
are new. The [comparison with prior work](../../PRIOR-WORK.md#distance-one-without-concavity)
discusses earlier results about scalar quotients and equivalent weights.

## Verification

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Analysis.Normed.Operator.Basic Mathlib.Analysis.SpecificLimits.Normed Mathlib.Analysis.Complex.Basic Mathlib.Data.Finset.Sort Mathlib.Tactic.Linarith Mathlib.Topology.Algebra.InfiniteSum.Real
lake build Check
~~~

[Check.lean](Check.lean) prints five statements and their axioms.
Only `propext`, `Classical.choice` and `Quot.sound` occur.

- [Definitions](AstraLive/Defs.lean) use an arbitrary injection,
  real or complex normed blocks and the finite-sum norm.
- [Greedy recursion](AstraLive/Greedy.lean) and
  [positive lower rates](AstraLive/Rates.lean) prove existence of
  coefficients in both cases.
- [The exact distance theorem](AstraLive/Solution.lean) proves
  `BlockWeight.distance_iff`, including the bounded-weight converse.

The quotient maps, weak nullity, comparisons of weights and extension
to oscillating weights have written proofs. The distinction between
the full space and the closure of finitely supported sequences matters.

Vincent Zhu directed the research. OpenAI Codex developed the proofs,
wrote the preprint and formalized the distance theorem. Separate Codex
sessions reviewed the arguments. This preprint has not been peer reviewed.
