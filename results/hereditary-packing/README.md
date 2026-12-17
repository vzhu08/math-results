# Distance one and ordinal ranks of hereditary families

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

[Araújo, Azevedo, Barbosa and Bezerra, Question 11.4](https://arxiv.org/pdf/2612.17760v1#page=39)
asks when a supremum equal to one is attained for **every infinite
set of coordinates**. The answer depends on the ordinal ranks of
the admissible sets. It is independent of the exponent.

## Which families have attainment?

Take a compact hereditary large family of finite sets containing the
singletons. Measure a sequence by the supremum of its finite
$p$-norms on these sets. Work in the full finite-norm space. For an
infinite set $B$, ask for a unit vector at distance one from the
sequences absolutely summable on $B$.

View admissible sets as increasing sequences, with rank zero at leaves.
Let $R(B)$ be the minimum root rank on an infinite subset of $B$.
**Attainment holds on every infinite set exactly when every $R(B)$
has a single term in Cantor normal form**, namely $\omega^\xi n$ for
a countable positive ordinal $\xi$ and a positive integer $n$.

For spreading families the original root rank suffices. All the
positive-order countable Schreier families pass. Allowing
one additional arbitrary point in each admissible set destroys
attainment on every infinite subset. The proof of Theorem 1 uses a
probability measure that leaves a prescribed rank for subsequent
choices and a separate obstruction from lower ordinal terms.

## A test for one fixed set

Choose successive nonempty admissible sets in $B$. For each prefix of
$k$ blocks put nonnegative weights on their union. Cap the total on
each admissible subset by one. **Can the blocks be chosen so the
maximum total is at least $k-1/2$ for every $k$?** This is equivalent
to attainment on $B$. The weights in each finite test may differ.

The paper proves an integer covering version, gives an isometric lift
from $\ell_\infty$ to the full space that remains isometric in the
quotient, and explains why failure of the rank condition on $B$ may
require passing to a smaller set to see nonattainment.

We believe both characterizations are new. See the
[dated comparison](../../PRIOR-WORK.md#distance-one-and-ordinal-ranks).

## Lean verification

Use Lean 4.36.0 and the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Analysis.MeanInequalities Mathlib.Analysis.Complex.Basic Mathlib.Topology.Algebra.InfiniteSum.Real Mathlib.Analysis.SpecificLimits.Normed Mathlib.Topology.Order.Compact Mathlib.Tactic.Linarith
lake build Check
~~~

[Check.lean](Check.lean) prints five declarations and their axioms.
Only `propext`, `Classical.choice` and `Quot.sound` occur.

- [Definitions](AstraLive/Defs.lean) express the norm and distance tests
  using finite power sums. The zero competitor forces both equalities.
- [Compactness](AstraLive/Compact.lean) and [successive selection](AstraLive/Selection.lean)
  prove the packing equivalence for weights.
- [Tail estimates](AstraLive/Tails.lean) and [Minkowski's inequality](AstraLive/Distance.lean)
  give `FamilyPacking.attainment_iff` for real and complex sequences,
  $1\le p<\infty$ and summability exponent $0<q\le p$.
- [The spare point obstruction](AstraLive/Solution.lean) proves
  coordinate decay and `FamilyPacking.no_spare`.

The ordinal theorem, integer covers, quotient lift and assertions
about compactness of the enlarged family have written proofs.

Vincent Zhu directed the research. OpenAI Codex developed the proofs,
wrote the paper and formalized the packing criterion and the obstruction
in Lean. Separate Codex sessions reviewed the mathematics. This
preprint has not been peer reviewed.
