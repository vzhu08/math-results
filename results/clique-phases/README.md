# Which part counts win under random completion?

**Vincent Zhu** · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Checks](#verification) · [Prior work](../../PRIOR-WORK.md#consecutive-clique-phases)

Start with an $n$-vertex graph. Add each missing edge independently
with probability $p$. Which starting graph produces the most new
copies of a clique on $r$ vertices in expectation?

[Zhao, Wang and Zhou](https://arxiv.org/html/2612.25514v1#S6.Thmthm2)
reduce this to choosing the number of parts in a balanced complete
multipartite graph. **The optimal number decreases one integer at a
time.** Our proposed proof of Conjecture 6.2 covers every fixed
$r\ge3$. At each interior switch exactly the two adjacent choices tie.
For example, for four vertices the optimal counts are 5, 4 and 3,
with switches near 0.231161 and 0.715351 in the limit.

## The phase theorem

Independently put $r$ balls in $s$ equally likely boxes. Let $M$ count
pairs in a common box. The limiting gain per set of $r$ vertices is

$$F_s(p)=\mathbb E[p^M\mathbf 1_{\{M>0\}}].$$

Write $a=r-1$ and let $b$ maximize $(s)_{r-1}/s^r$ over $s\ge a$,
with $(s)_k$ a falling factorial. This maximizer is unique. There are
strictly ordered thresholds from $\tau_{b+1}=0$ to $\tau_a=1$.
For $\tau_{s+1}<p<\tau_s$, the unique winner is $s$. At $\tau_s$ with
$a<s\le b$, exactly $s-1$ and $s$ win, and the difference crosses
with nonzero derivative. For $r=3$ there is just one phase.

For each fixed $r$ the same winning sequence holds over all starting
graphs for all sufficiently large $n$. Every switch moves to the left
by $c_{r,s}/n+O_r(n^{-2})$ with $c_{r,s}>0$. Theorem 1.1 and Section 3
of the paper give the proof and the coefficient. We use the earlier
[solution of the separate Problem 6.3](https://github.com/the-omega-institute/trureturing/issues/45800#issuecomment-7871303308)
for the first-order expansion in value. Small finite orders remain
outside this statement.

The key comparison conditions on the number of occupied boxes and
examines the box of a randomly selected ball. A likelihood-ratio
inequality orders adjacent gains as $p$ varies. Three-row determinants
give strict concavity against the probability of escaping the cutoff,
which rules out skipped choices. Theorem 2.1 also works for positive
log-concave cell weights, convex collision costs and an occupied-box
cutoff from 2 to $r-1$. Examples include uniform weak compositions,
sampling without replacement from equal classes, and symmetric
Dirichlet–multinomial laws with parameter at least one. Corollary 2.3
finds the unique best randomized choice with fixed escape probability.

We believe this full phase theorem, the signed finite shift and the
allocation extension are new. See the [dated comparison](../../PRIOR-WORK.md#consecutive-clique-phases).

## Other target graphs

Here we restrict the starting objects to balanced complete multipartite
graphons. If the target is a simple graph with $m$ edges and $T$ triangles,
let $M$ count its monochromatic edges under independent uniform $s$-coloring.
For fixed $\varepsilon>0$ and all sufficiently large $m$, every maximizing
part count for $0<p\le1-\varepsilon$ satisfies, with $t=1-p$ and
$L=-\log(1-p)/p$,

$$s=\frac mL+\frac Tm\left(1+t+t^2-\frac{2(1+t)}{L}\right)+O_\varepsilon(1).$$

The winners move by single steps. For chordal targets with sufficiently
many edges this continues all the way to $p=1$ from below, ending at
the clique number minus one. Theorem 4.2 locates all switch levels
$L(\tau_s)$ to order $1/m$. Stars attain this error order. The proof
uses a forest expansion with uniform derivative bounds and, for the
last switches, the factorization of the chromatic polynomial.
A [separate application](../monochromatic-poisson/README.md#sharp-error-for-graphs)
gives a two-sided total variation bound.

We believe the triangle correction, consecutive phases and uniform
chordal switch estimates are new. See the [comparison for graph targets](../../PRIOR-WORK.md#completion-for-graph-targets).
Optimality among unrestricted hosts is asserted here only for cliques.

## Verification

The two [Lean proofs](AstraLive/Solution.lean) establish the discrete
maximization steps under strict increase of the coordinate and strict
decrease of successive normalized slopes. The first identifies the
maximizers at a tie. The second certifies the unique maximizer from the
neighboring comparisons. [Check.lean](Check.lean) names both declarations
and prints their axioms. The allocation, finite-host and asymptotic
arguments have written proofs.

With [Lean 4.36.0](lean-toolchain) and the [pinned Mathlib](lakefile.toml)
run the following in this directory. The Python checks use only the
standard library, version 3.7 or later.

~~~sh
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.Field.Basic Mathlib.Order.Interval.Set.Basic Mathlib.Order.Monotone.Basic
lake build Check
python3 -B check.py
python3 -B shifts.py
~~~

The Lean axiom check uses only `propext`, `Classical.choice` and `Quot.sound`.
The [occupancy check](check.py) tests 25 histograms, 2,752 ratios
and 4,032 slope signs. The [finite check](shifts.py) finds 45 strictly
ordered triples of root brackets at orders 100003, 200003 and in
the limit, for clique sizes 4 through 8. The brackets alone do not
prove uniqueness. The [forest check](../monochromatic-poisson/graph_check.py)
tests the underlying polynomial identity on all labeled five-vertex
graphs for two and three colors.

Vincent Zhu directed the research. OpenAI Codex agents identified the
question, developed the proofs and computations, wrote the paper and
formalized the two lemmas. Separate Codex sessions reviewed the arguments.
The paper has not been peer reviewed.
