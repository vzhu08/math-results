# Poisson limits for monochromatic hyperedges

**Vincent Zhu** · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Checks](#verification) · [Prior work](../../PRIOR-WORK.md#poisson-limits-for-monochromatic-hyperedges)

Independently color each vertex uniformly with one of $c$ colors. An edge
is hit when all its vertices have the same color. Can the probability
of **no hits** tell us whether all the individual hit indicators behave
like independent Poisson variables? Under bounded edge sizes and bounded
expected count, the answer is yes.

The paper gives proposed proofs of a zero-count criterion, quantitative
answers to [Xie and Bhattacharya, Remark 2.6](https://arxiv.org/pdf/2412.00610v1#page=16),
and a joint convergence criterion for the overlapping layers in their
[Section 1.3](https://arxiv.org/pdf/2412.00610v1#page=7). The number of
layers is fixed. The graph case also has a separate sharp rate below.

## One test for the labeled law

Take a finite family of distinct vertex sets of sizes from 2 to a
fixed $R$. Write $X_e$ for the hit indicator, $q_e=c^{1-|e|}$ for its
mean, $T$ for their sum, and $\mu=\mathbb E T\le M$. As $c$ tends to
infinity, the following statements are equivalent.

1. The probability of a proper coloring is $e^{-\mu}+o(1)$.
2. The law of $T$ approaches Poisson with mean $\mu$ in total variation.
3. The law of the full vector approaches independent Poisson variables
   with means $q_e$ in total variation.
4. One can delete edges of vanishing total expected contribution so
   that on the retained family the variance minus the mean tends to zero.

Theorem 1.1 gives finite bounds in both directions. In particular, the
original variance may diverge. To force a hit, keep the color of a
vertex with the largest incident expected count. The cost of changing
other edges at a single vertex can then be charged to pairs. In the
reverse direction we remove clusters triggered by rare common colors
and integrate a generating-function identity to bound the remaining
overlaps from the probability of zero hits.

## Rates and overlapping layers

Let $V=\operatorname{Var}T-\mu+\sum_e q_e^2$, the sum of covariances
over ordered distinct edges. Write $\eta=c^{-1/2}$ if any pair occurs
as an edge, and $1/c$ otherwise. The field error is at most a constant
times $V+\eta$.

For two uniform layers use the same vertex colors and count an edge shared
by both in both totals. At matching expected counts, the Poisson comparison
has a common component of mean equal to the expected number of shared hits.
The rate for equal edge sizes is $O(V_1+V_2+\eta)$. Different sizes add
$O(\sqrt{V_2})$, where the second layer has larger edges. Nested pairs
and triples show why the square root is necessary. Theorem 4.1 includes
the changes of parameters for fixed target laws.

For any fixed number of possibly overlapping layers with bounded total
mean, suppose each marginal approaches Poisson at its own mean. Joint
convergence holds exactly when every membership intensity converges.
This is the sum of $q_e$ over edges belonging to exactly a given nonempty
subset of the layers. In the limit each such subset receives an independent
Poisson variable with that parameter. Add its value into each member layer.

## Two passes when means escape

A family of $c^2$ triples sharing a fixed pair, with private third vertices,
has mean one. It contributes at all with probability at most $1/c$.
Thus an actual mean can exceed the limiting Poisson parameter.

For any fixed scan order, accept an edge if forcing it increases the
expected count among previously accepted edges by at most one. Call the
result $J$. Apply the same rule from scratch on the rejected edges to get
$J^*$. Theorem 6.1 says $T$ converges to a given Poisson law exactly when
the following hold.

- The expected count in $J$ converges to the target mean.
- $V(J)$ and the expected count in $J^*$ tend to zero.

The [algorithm](greedy.py) uses a bounded number of arithmetic and
dictionary operations per edge at fixed $R$, excluding bit costs.
For arbitrary Poisson marginal limits, apply the first pass to each
layer before computing membership intensities. This gives the exact
joint convergence test even when the original means fail to converge.

We believe the rates in the general hypergraph setting, the one-event
and two-pass criteria and the characterization for overlapping layers
are new. See the [dated comparison](../../PRIOR-WORK.md#poisson-limits-for-monochromatic-hyperedges).

## Sharp error for graphs

For every simple graph with $m\ge1$ edges and $b$ triangles and
$m/c\le M$, the two total variation errors for the scalar count and
the full vector are both of order

$$\frac{m+b}{c^2}.$$

The constants depend only on $M$. When $m$ is comparable to $c$,
triangle-free graphs give order $1/c$ and cliques give order $1/\sqrt c$.
Theorem 7.1 isolates a signed third difference for each triangle in
the multivariate generating function. The same forest expansion
[locates the optimal part count in random completion](../clique-phases/README.md#other-target-graphs).

We believe the two-sided graph-specific bounds and signed expansion
are new. See the [graph comparison](../../PRIOR-WORK.md#sharp-poisson-error-for-graphs).
The paper makes no assertion of uniform constants as $m/c$ grows unbounded.

## Verification

The [labeled Poisson proof](labelled/README.md) verifies the Section 2
upper bound for every event of the count vector and gives an explicit
constant for the bounded-mean rates. Run `lake build Check` inside
`labelled` for the eight checked declarations. The proof uses the
ordered overlap sum directly. The variance identity, the converse
from zero hits, the two-pass test and the sharp graph rates remain
written arguments.

The [earlier Lean source](AstraLive/Solution.lean) proves two deterministic
inequalities. One bounds a sum of pair weights times the smaller
endpoint intensity. The other absorbs a square-root error in two coupled
inequalities, as needed at the end of Section 3. [Check.lean](Check.lean) lists
both theorem statements and prints their axioms.

With [Lean 4.36.0](lean-toolchain), the [pinned Mathlib](lakefile.toml)
and Python 3.7 or later, run these commands in this directory.

~~~sh
lake exe cache get Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build Check
python3 -B enumerate_checks.py
python3 -B greedy.py
python3 -B graph_check.py
~~~

Only `propext`, `Classical.choice` and `Quot.sound` occur in the Lean
axiom check. The [coupling checks](enumerate_checks.py) cover 29,875
colorings and three nested examples. The [two-pass check](greedy.py)
compares 330 seeded edge lists against direct sums and tests five
loss-of-mean examples. The [forest check](graph_check.py) reproduces the
entire labeled histogram on all 1,024 five-vertex graphs at two and
three colors, giving 2,048 comparisons.

Vincent Zhu directed the research. OpenAI Codex agents developed the
proofs, computations and manuscript and wrote the Lean formalizations.
Separate Codex sessions reviewed the arguments. The paper has not
been peer reviewed.
