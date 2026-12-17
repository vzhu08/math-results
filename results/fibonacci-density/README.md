# The sharp Fibonacci density in sets with more sums than differences

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

[Full Lean proof](AstraLive/Density.lean) · [Build instructions](#lean-verification)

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

[The final theorem](AstraLive/Density.lean) proves that one half is the
**least attained lower limit** of the fraction outside the Fibonacci
sequence. It quantifies over every sequence of finite integer sets with
more sums than differences and cardinality tending to infinity.
[The definitions](AstraLive/Model.lean) count zero as Fibonacci.

The proof has two parts.

1. [The construction](AstraLive/Solution.lean) has exactly one extra sum.
   [Exact counts and limits](AstraLive/Limit.lean) give $n+3$ Fibonacci
   and $n+21$ other elements for every $n\ge4$. The outside fraction
   tends to one half.
2. [The counting bound](AstraLive/Gap.lean) works for any finite selection
   of a positive sequence with ratios at least $q>1$, together with any
   disjoint finite set of other elements. The constant depends only on $q$.
   [Counting overlaps](AstraLive/Triple.lean) and [charging repeated sums](AstraLive/Payment.lean)
   control the two directions of mixed differences. [The integer case](AstraLive/Integers.lean)
   separates zero before applying the estimate to the positive Fibonacci
   numbers. Normalizing the resulting error proves the universal lower bound.

For Question 3.4, [`maximum_count`](AstraLive/Integers.lean) proves the
existence and two-sided bounds for $M(r)$ above for every $r\ge25$.
It does not compute $M(3)$.

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).
Run these commands from this directory.

~~~sh
lake exe cache get $(sed -n 's/^import \(Mathlib\.[a-zA-Z0-9_.]*\).*/\1/p' AstraLive/*.lean | sort -u)
lake build Check
~~~

[Check.lean](Check.lean) prints all fourteen declarations and their
axioms. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The [first preprint](paper.pdf) describes the five declarations available
when it appeared. This project adds the counts, graph estimates and limits.

Vincent Zhu directed the research. OpenAI Codex developed the proofs,
wrote the paper and formalized the results. Separate Codex sessions
reviewed the mathematics. This preprint has not been peer reviewed.
