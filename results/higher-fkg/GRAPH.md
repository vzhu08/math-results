# Higher FKG inequalities on sparse graphs

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe [the all-order graph theorem](../../PRIOR-WORK.md#higher-correlations-on-sparse-graphs) is new.

Lieb and Sahi, [arXiv:2107.09838v2, Conjecture 1.1](https://arxiv.org/pdf/2107.09838v2),
ask for nonnegativity of
$$
 E_N=\sum_{\sigma\in S_N}(-1)^{c(\sigma)-1}
       \prod_{B\text{ cycle of }\sigma}\mathbb E\prod_{i\in B}f_i ,
$$
where $N$ is a nonempty finite set of labels, $c$ counts cycles
and the functions are nonnegative and increasing under an FKG law.

**Theorem.** Use independent bits on the vertices of a finite
loopless multigraph. For every edge take an arbitrary nonnegative
increasing function of the two incident bits. Unary functions
and constants may be added freely. If every nonempty subgraph
has a vertex of degree at most two, counting parallel edges,
then $E_N\ge0$ at all biases. This includes cycles, subdivisions
of arbitrary simple graphs with every edge subdivided, and
simple graphs of treewidth at most two.

More precisely use success and failure weights $p_v,q_v$ with
probability $p_v/(p_v+q_v)$, and count by $d_v$ the number of
listed functions allowed to use bit $v$. Then
$$
 E_N\prod_v (p_v+q_v)^{d_v}
$$
is a polynomial with nonnegative coefficients. Zero weights
with a nonzero sum follow by continuity.

## Bookkeeping by label sets

Use commuting $x_i$ with $x_i^2=0$, and order series coefficientwise.
For any remaining family indexed by $R$ put
$$
 T=(1-\sum_{i\in R}x_i f_i)^{-1},\qquad
 \phi=\exp(-\mathbb E\log T),\qquad H=\mathbb E T.
$$
Write $D$ for the Euler operator, multiplying a homogeneous
component by its degree. The coefficient at a nonempty label
set $S$ in $1-\phi$ is $E_S$. Indeed $\mathbb E\log T$
has coefficient $(|S|-1)!\mathbb E\prod_{i\in S}f_i$, accounting
for one cycle. This is the exponential formula in Appendix A
of Lieb–Sahi. Adjoining a label with function $a$ gives, for
the terms containing that label after dropping its variable,
$$
 H_a=\phi\,\mathbb E(aT).
$$
In particular $\phi H=1+(D-1)(1-\phi)$, since
$D\phi=\phi(1-H)$.

Whenever a coefficient involves only labels in $S$, reserve
one factor $p_v+q_v$ for each incidence at $v$ of those labels.
Products on disjoint label sets use disjoint budgets. A moment
of a nonnegative function of the listed bits has nonnegative
coefficients after clearing one factor per bit, by summing over
assignments. Unused factors may always be restored. In particular
if two labels are replaced by their product, their combined
budget covers every bit the product uses.

## Removing a principal event

By multilinearity and level sets the functions can be taken
Boolean. A nonzero principal event $a$ requires specified bits
to be one, with the empty requirement allowed. Conditioning
on it fixes those bits. With $H^a,\phi^a$ computed in that law,
$$
 H_a = \Pr(a)\,\exp\{\mathbb E[\log T(X^a)-\log T(X)]\}
                 \,\phi^a H^a ,
$$
where $X^a$ forces the required bits in the original sample.
This follows by substitution in $H_a$. Every coefficient of the
logarithmic difference is nonnegative pointwise by monotonicity,
and has the stated budget because forcing uses no new bit.
Exponentiating respects the budget by disjointness. The factor
$\Pr(a)$ uses the removed label. The remaining $\phi^a H^a$
is nonnegative with its budget as soon as the assertion holds
for every nonempty subfamily after restriction. Use positive
weights in this argument. Equality of the resulting polynomials
then gives the coefficient assertion. This reduction also works
for a principal event with any number of required bits.

## Removing a bit that switches two events on

Suppose two functions are $X\vee a,X\vee b$ with a fresh
independent bit $X$ of weights $p,q$ and events $a,b$ on
the old bits. The remaining labels $R$ do not use $X$.
Write
$$
 A=\mathbb E(aT),\quad B=\mathbb E(bT),\quad C=\mathbb E(abT),
 \quad V=\mathbb E(abT^2),\quad W=\mathbb E T^2.
$$
The series for terms containing both new labels, with their
variables removed and denominator $(p+q)^2$ cleared, is
$$
 \phi\{(p+q)(qV+pW)-(qA+pH)(qB+pH)\}.
$$
The same-cycle contribution and the two different cycles give
the two terms. Since $DT=T^2-T$, this equals
$$
 q^2\phi(V-AB)+p(p+q)D(\phi H)
       +pq\{D(H_{ab})+\phi H\,\mathbb E[(1-a)(1-b)T]\}. \tag{1}
$$
To check, use $D(H_{ab})=\phi(V-HC)$ and
$D(\phi H)=\phi(W-H^2)$. In particular the mixed coefficient
requires only a joint event and a joint failure moment.
The series $\phi(V-AB)$ is precisely the two-label series
for $a,b$ on the old bits.

## Closing the induction

Induct lexicographically on the number of labels and then
the number of available bits. An empty background gives
$\phi H=1$. A zero function gives zero. Remove any nonzero
principal event as above, since deleting labels and fixing
bits preserves the graph condition. The only remaining Boolean
functions are disjunctions on two different bits.

Take a vertex incident to one or two remaining edges, omitting
isolated vertices. In degree one, condition on its bit. Only
one cycle involves the bit, so the answer after clearing that
factor is the weighted sum of the two restrictions. In degree
two apply (1). At the low setting $a,b$ are single bits.
Their product is a principal event even if the neighbors
coincide. Thus the first term reduces the number of bits,
and the terms with $\phi H$ use smaller families. For $H_{ab}$
remove the principal event and apply induction on the remaining
graph. The final failure moment is pointwise nonnegative before
taking expectation, with the budget for $a,b$ and its share of
$R$. This proves the assertion, including all coefficient signs.

The identity applies much more generally than this closure
argument. A bit used in three disjunctions produces a different
mixed term. The unrestricted conjecture is still open.
