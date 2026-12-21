# Odd regular graphs whose weakly external cuts are far from bisections

Version 1 · December 20, 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

Shapko, Yurov, Iarochkin, Mamleev and Solganik ask in
[Question 8.7](https://arxiv.org/pdf/2612.27709v1#page=64) whether
a regular graph can lack a bisection in which every vertex has at least
$\lfloor(d-1)/2\rfloor$ neighbours on the other side. **Yes.** The first
example in this family is a connected graph on 522,060 vertices of
degree 242,409. In every bisection at least one vertex has fewer than
121,204 neighbours across the cut.

## A linear lower bound on the difference in sizes

For each odd integer $T\ge3$ the graph is connected and simple, with
$n=174020T$ vertices and degree $d=80803T$. If every vertex has at
least $(d-1)/2$ neighbours across a cut, the sizes of the two sides
differ by more than $T=n/174020$. Even a sublinear allowance for
imbalance fails along this sequence. The degree grows with the order.

[Section 2](paper.pdf#page=2) gives an 18-vertex graph and 18 positive
integer weights. Replace each vertex by an independent set of size
$T$ times its weight and each edge by all edges between the two sets.
A set split between the two colours must see a neighbour imbalance
of exactly one in absolute value. A signed-sum obstruction rules out
splitting every set. For the remaining cases, integer elimination
bounds the possible signs on the monochromatic sets simultaneously
for every allowed scale. The same base graph admits a qualifying
bisection at $T=1$ and at every even positive scale.

We believe the [odd-degree examples and linear imbalance bound](../../PRIOR-WORK.md#odd-regular-graphs-and-bisections)
are new, with moderate confidence.

## Verification

The [written proof](paper.pdf) uses a finite computation. From this
directory, with Python 3.7 or later and the pinned Lean toolchain, run

```console
python -B check.py
lake build Check
```

The [integer checker](check.py) verifies the graph, the two extreme
cases and the bisection at scale one. It checks 262,142 nonempty proper
sets of mixed parts. Of 3,037 sign assignments up to reversal that pass
the equations, 3,019 violate a size bound and 18 violate the condition
on a monochromatic part. The proof relies on this enumeration.

The pinned Comparator verified only [AstraLive.row_reject](AstraLive/Solution.lean),
the scalar rejection implication for an inequality in Lemma 3 with
$K>0$ and $K|u|\le T$. The proof uses $K=1$. The graph argument and
the enumeration are outside Lean. The [build check](Check.lean) uses
Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
It reports only `propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents found the
construction, wrote the proof and verification code, and performed two
independent reviews. The second review reproduced the full count
without the pruning shortcut. The paper has not been peer reviewed.
