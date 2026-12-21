# The largest convexification error of a monomial on a nonnegative box

**Vincent Zhu** · Research direction · 20 December 2026 · Version 1

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact examples](check.py) · [Prior work](../../PRIOR-WORK.md#monomial-errors-on-nonnegative-boxes)

## One diagonal gives the largest error

Take the convex hull of the graph of a function on a box. Above each point
of the box, the hull contains a vertical segment. How far can either end
of that segment lie from the graph?

For $f(x)=\prod_i x_i^{p_i}$ with real $p_i\ge 1$ on
$B=\prod_i[a_i,b_i]$, $0\le a_i<b_i$, define $g(t)=f(a+t(b-a))$.
The largest vertical distance occurs at the upper endpoint of a segment
above this diagonal.
[Theorem 1](paper.pdf#page=1) gives its exact value

$$
\max_{0\le t\le1}\bigl((1-t)g(0)+t g(1)-g(t)\bigr).
$$

For example, take $x_1^2x_2$ on $[0,1]\times[1,3]$. The diagonal
gives $g(t)=t^2+2t^3$. Maximizing $3t-g(t)$ gives
$t=(\sqrt{19}-1)/6$.

## The envelope comparison

[Adams, Gupte and Xu, §4.1.2](https://arxiv.org/pdf/1704.00424v3#page=24)
conjectured that the maximum error below the multilinear product on
$[1,r]^n$ never exceeds the maximum error above it. The formula proves
this for every integer $n\ge2$ and every $r>1$.

[Theorem 5](paper.pdf#page=4) keeps just the first and last lower
supporting planes from their Proposition 4.1. Even with this relaxation,
the maximum lower error is strictly smaller than the maximum upper error
when $n>2$. At $n=2$ all three errors coincide at $(r-1)^2/4$.

The argument for the lower error uses one midpoint for every term.
[Theorem 2](paper.pdf#page=2) therefore also works for nonnegative sums
of products of continuous, nonnegative, nondecreasing convex factors of
individual coordinates. The diagonal formula above concerns a single
product. The proof first moves a maximizer to an edge of an ordering
simplex, then varies each fixed coordinate without decreasing the gap.

## Verification

The paper gives written proofs. Two independent AI reviews supported the
main arguments. Corollary 4 makes the coefficient comparison explicit
by sampling without replacement. The paper has not been peer reviewed.

The pinned Lake Comparator verified [AstraLive.monomial_chord](AstraLive/Solution.lean).
For integers $n\ge2$, $0\le i\le n$ and real $r\ge1$, it proves

$$
\left(1+\frac{i}{n}(r-1)\right)^n-r^i
\le \frac{1+r^n}{2}-\left(\frac{1+r}{2}\right)^n.
$$

The left side ranges over the candidates in the lower error formula
of Adams, Gupte and Xu, Theorem 1.3, for $1\le i<n$. The right side
is the midpoint chord gap and hence a lower bound on the maximum upper
error. This application, the general diagonal formula and the two-plane
bound have written proofs.

Run `lake build Check` here with Lean 4.36.0 and the pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [check](Check.lean)
reports only `propext`, `Classical.choice` and `Quot.sound`.

Run `python -B check.py` in this directory with Python 3.7 or later.
The script checks 121,831 coefficients through dimension 70 and 693
rational comparisons of the two planes through dimension 100. These
examples use the seven ratios in Figure 1 of Adams, Gupte and Xu.

## Earlier work

We believe the general diagonal formula, the all-parameter comparison
and its two-plane strengthening are new, with moderate confidence.
The [dated comparison](../../PRIOR-WORK.md#monomial-errors-on-nonnegative-boxes)
explains the earlier envelope formulas and the limitation of the thesis search.

Vincent Zhu directed the research. OpenAI Codex agents developed and
reviewed the arguments, prepared the manuscript and ran the checks.
