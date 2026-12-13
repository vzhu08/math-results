# Many distinct counts with at most four leaves per spine vertex

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

Codex developed the construction, checker and formalization. Independent
Astra sessions reviewed the argument and drafted the one-step estimate and
logarithmic limit argument in Lean.

## The bound

Write $A_4(N)$ for the number of distinct independent-set counts through $N$
from nonempty caterpillars with at most four leaves attached to each vertex
of a designated spine. Include the empty independent set. For $N\ge129$,

$$
A_4(N) \ge (N/129)^{13/20}.
$$

This also bounds the unrestricted $A(N)$ of the [upper bound](README.md)
from below, and holds there for every $N\ge0$ since the empty graph gives 1.
Every graph used for $A_4$ is a tree, so the lower growth exponent for all
trees is at least $0.65$. This improves on the explicit $0.1966\ldots$ in
[Chan, Heilman and Panova, arXiv:2604.19094v1, Theorem 1.3, p. 3](https://arxiv.org/pdf/2604.19094v1#page=3).
They do not optimize their exponent. The comparison here is to that version.
The positive lower density conjecture for all trees remains open in this work.

## Recovering the parent

As in the upper bound, use the pair $(t,e)$ of total and tip-omitting
independent-set counts. Adding a tip with $a$ leaves gives

$$
(u,v)=M_a(t,e)=(2^a t+e,2^a t).
$$

Using every pair starting with $(1,1)$ would give collisions. The additions
$0,1$ in that order and the single addition $2$ both produce $(5,4)$.

Instead use pairs in the strict cone $e<t<2e$. The word consisting of the
digit 1 gives $(3,2)$ in this cone. Each child stays in the cone since
$0<e<v$. Recover the old $e=u-v$, then recover $a$ from the disjoint intervals

$$
2^a e < v < 2^{a+1} e,
$$

and finally $t=v/2^a$. Thus all images of distinct parent-digit pairs are distinct.
Every integral parent in this cone has $t\ge3$, $e\ge2$, so no child is $(3,2)$.

## A weight that grows under branching

Put $D=11t+5e$, $s=13/10$ and assign weight $D^{-s}$ to each pair.
The sum of the weights of its children for $a=0,\ldots,4$ is at least
its weight. To check this, set

$$
R_a=\frac{16\cdot2^a t+11e}{D},\qquad
r_a=R_a(3,2),\qquad
q_a=\frac{c_a}{10000}.
$$

The following integers suffice for a rational certificate.

| $a$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $43r_a$ | 70 | 118 | 214 | 406 | 790 |
| $c_a$ | 5306 | 2691 | 1241 | 540 | 227 |

Direct powering gives $q_a^{10}r_a^{13}\le1$ in each column. For $x>0$,
AM–GM on thirteen copies of $x$ and ten of $x^{-s}$ gives
$x^{-s}\ge (23-13x)/10$. Hence

$$
R_a^{-s}\ge q_a(R_a/r_a)^{-s}\ge q_a(23-13R_a/r_a)/10.
$$

Summing, subtracting 1 and multiplying by $D$ gives the lower bound

$$
D\left(\sum_{a=0}^4 R_a^{-s}-1\right)\ge
\frac{1907208083463(t-e)+269485908037(2e-t)}{101241581000000}\ge0.
$$

This proves the weight inequality without rounding.

## Counting distinct values

For $N\ge129$, let $P$ consist of all strict pairs realized by the restricted
words and satisfying $3D\le N$. This finite set contains $(3,2)$, where $D=43$.
Let $C$ consist of their five children per parent and put $B=C\setminus P$.
Write $w(S)$ for the sum of the weights on a set of pairs. By injectivity
and the weight inequality, $w(C)\ge w(P)$. The initial pair is missing
from $C$, so

$$
w(B)=w(C)-w(C\cap P)\ge w(P\setminus C)\ge43^{-s}.
$$

Every child satisfies $u+v=2^{a+1}t+e\le32t+e\le3D\le N$.
Both $u$ and $u+v$ are realized by restricted words, the second by adding
one bare tip. Thus $(u,v)\mapsto(u,u+v)$ injects $B$ into the square of
the restricted spectrum. Every pair in $B$ has $D>N/3$, giving

$$
43^{-s}\le w(B)\le |B|(N/3)^{-s}\le A_4(N)^2(N/3)^{-s}.
$$

Taking square roots proves the bound.

## All finite trees

Let $F(N)$ be the number of distinct independent-set counts through $N$ for
nonempty finite trees. To see directly that $F(N)\ge A_4(N)$, orient each
edge of a nonempty spine construction toward its current tip. When adding a
new tip, point the old tip (if present) and the new leaves toward it. Every
vertex can reach the new tip, and every edge is assigned to a non-tip
vertex, at most one per vertex. A connected graph on $v$ vertices with
at most $v-1$ edges is a tree. The [formal inclusion](AstraLive/Trees.lean)
uses Mathlib's connected and acyclic graph definition.

For $N\ge129$, taking logarithms now gives

$$
\frac{13}{20}-\frac{13\log129}{20\log N}\le
\frac{\log F(N)}{\log N}\le1.
$$

Thus the lower growth exponent defined on p. 3 of the paper is at least
$13/20$. Adding the empty tree would change the count by at most one and
leaves this conclusion unchanged. This argument provides no positive
constant lower bound for $F(N)/N$.

## Checks and open step

Run `python3 -B check.py` for the rational comparisons,
the collision and the finite experiment. Starting with $(3,2)$ and branching
until $3D>100000$ gives 19,541 terminal pairs and 12,241 distinct integers
in their two projections. The experiment uses only descendants of $(3,2)$.
The argument above and [Lean proof](AstraLive/Lower.lean)
sum over all eligible parents. See the [replay instructions](VERIFICATION.md).

Counting pairs loses a square root in passing to single values. A sharper
bound on how many terminal pairs can have the same first coordinate could
improve the exponent. No optimality or priority claim is made.
