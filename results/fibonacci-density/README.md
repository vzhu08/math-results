# The sharp Fibonacci density in sets with more sums than differences

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

[Chu, Question 3.3](https://arxiv.org/pdf/2612.25432v1#page=23) asks for
the smallest possible asymptotic fraction of non-Fibonacci numbers
in sets of integers with more distinct sums than differences (MSTD sets).

**The answer is one half.** This is an infimum of lower limits over
sequences with cardinality tending to infinity. It does not bound every
finite example. We include zero among the Fibonacci numbers.

## Two bounds that meet

For a positive integer sequence $\Lambda$ growing by a factor of at
least $q>1$, put $m=|A\cap\Lambda|$ and $r=|A\setminus\Lambda|$.
We prove the following bound for every finite set $A$ of integers.

$$
|A-A|-|A+A|\ge\frac{(m-r)(m+3r)}2-O_q(m+r^{3/2}).
$$

In particular, $m\le r+O_q(1+\sqrt r)$ for MSTD sets. The proof
compares a difference counted in both directions with repeated sums.
Make a graph on the entries outside the sequence. Label an edge by
two sequence terms with the same sum as its endpoints. Counting
paths with disjoint labels lets us assign a single term to each
vertex and keep all but $O_q(r^{3/2})$ relevant edges.

For the other direction, take $n\ge4$ consecutive Fibonacci numbers
starting at 144. Add two nearby points at each of the first two and
last two terms. Reflect this block across 3 and join it to a translate
of Conway's eight-element example. The result has $n+3$ Fibonacci
elements, $n+21$ other elements and **one more sum than difference**.

Consequently the maximum $M(r)$ in Question 3.4 satisfies
$r-18\le M(r)\le r+O(\sqrt r)$ for $r\ge25$. This answers the
growth question. The paper leaves exact finite values such as $M(3)$
undetermined.

[Earlier work](https://github.com/the-omega-institute/trureturing/pull/45074)
had already ruled out the proposed value by proving a lower bound of
$\sqrt2-1$. We believe the exact answer and the quantitative lacunary
estimate are new. See our [comparison](../../PRIOR-WORK.md#sharp-fibonacci-density).

## Lean verification

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Data.Nat.Fib.Basic Mathlib.Tactic.Linarith
lake build Check
~~~

[Check.lean](Check.lean) lists all five declarations and their axioms.
Only `propext`, `Classical.choice` and `Quot.sound` occur.

- [Definitions](AstraLive/Defs.lean) specify the actual integer sets,
  sums, differences and Fibonacci numbers.
- [Separation](AstraLive/Blocks.lean) and [coverage](AstraLive/Coverage.lean)
  prove the block properties, at most $2n+24$ elements and a subset
  of $n$ Fibonacci numbers.
- [Symmetric extension and excess one](AstraLive/Solution.lean) prove
  the exact cardinality difference for every $n\ge4$.
- [Counting inequalities](AstraLive/Counting.lean) verify the numerical
  star bound and final subtraction from their stated hypotheses.

The graph counts, exact composition of the examples and limiting
arguments have written proofs. Vincent Zhu directed the research.
OpenAI Codex developed the proofs, wrote the paper and formalized the
indicated results. Separate Codex sessions reviewed the mathematics.
This preprint has not been peer reviewed.
