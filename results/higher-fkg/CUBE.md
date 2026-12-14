# A counterexample to the neighborhood criterion for realizability

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe the open set of nonrealizable laws with strictly positive Gram factors is new.
See the [dated comparison](../../PRIOR-WORK.md#neighborhood-realizability).

Nikita Gladkov's UCLA dissertation
[*Inequalities for connectivity events in Bernoulli percolation*
(2025), pp. 106–108](https://www.math.ucla.edu/~pak/papers/Gladkov-thesis.pdf#page=120)
gives a necessary matrix test in Theorem 5.4.2. Conjecture 5.5.1
asks whether passing the test throughout a neighborhood suffices
for realizability. We take a neighborhood relative to the probability
simplex, allowing the witness matrix to vary with the vector.

**Counterexample.** Let $P$ be the three-bit Boolean cube, numbering
the subsets of three elements by their masks $0,\ldots,7$. Put
$$
 n=(15,11,11,13,11,13,13,13)^T,\quad
 \mu=n/100,\quad \epsilon=10^{-12},\quad
 x=(1-\epsilon)\mu+\epsilon e_7 .
$$
On some open neighborhood of $x$, every probability vector $y$
passes (5.9) even with a positive definite matrix that is a Gram
matrix of strictly positive vectors. None is a limit of increasing
images of independent bits. In particular none is realizable.

## Exclusion by the independence bound

Use the three coordinate events $A,B,C$ in [the quantitative
independence theorem](KAHN.md). Under $\mu$ all singles have
probability $1/2$, pairs $26/100$ and the triple $13/100$.
In particular $r=s=0$ and $g=1/100$. The finite implication
of [Kahn, Theorem 2](https://arxiv.org/pdf/2210.08653#page=2)
already excludes $\mu$ itself from finite realizability.
The quantitative estimate allows the perturbation.

Under $x$,
$$
 a\ge 1/2,\qquad
 g=(1-\epsilon)(1/100+\epsilon/4)\ge 1/100,\qquad
 \delta=(74/100)\epsilon(1-\epsilon)\le10^{-12}.
$$
The left side of (1) in the linked proof is at least
$200^{-3}$, while the right side is at most
$288\cdot10^{-12}(2+\log(2\cdot10^{12}))<200^{-3}$.
Here $d(2+\log(2/d))$ is increasing for $0<d\le1$.
The inequality is strict and persists on a neighborhood.

## Eight orbits of squares

Write $F$ for the $8\times12$ oriented cover matrix with column
$e_b-e_a$ for each edge $a\lessdot b$. Write $[ab]$ for the unit
vector at that edge in the 12-dimensional edge space. For a
probability vector $y$ put $C(y)=\operatorname{diag}(y)-yy^T$.
Use the following list of pairs $(\lambda,v)$.

| Weight | Edge vector |
|---:|---|
| 312 | $[37]$ |
| 75 | $[01]+[02]$ |
| 69 | $[01]+[13]$ |
| 711 | $[01]+[23]$ |
| 195 | $[01]+[67]$ |
| 156 | $[13]+[23]$ |
| 117 | $[13]+[46]$ |
| 624 | $[13]+[57]$ |

Set
$$
 M_0=\frac{1}{60000}
       \sum_{(\lambda,v)}\lambda\sum_{\pi\in S_3}
                         (\pi v)(\pi v)^T ,
$$
where permutations act on bits, retaining multiplicities.
Direct expansion gives
$$
 60000 F M_0 F^T=6(100\operatorname{diag}(n)-nn^T).
$$
The expansion is checked as an integer matrix identity in
[the script](check_cube.py) and as a quadratic form in Lean.
Thus $F M_0 F^T=C(\mu)$. The vectors span edge space. The first
orbit supplies all three top edges. The fifth then gives all
bottom edges by subtraction. The third now gives every middle
edge. Thus $M_0$ is positive definite.

## Interior and the perturbation

There is a strictly positive vector $v$ with $Fv=e_7-\mu$.
Send the mass of every lower vertex to the top, splitting it
equally among all ascending paths from that vertex. Every edge
is the first step of some such path. Therefore
$$
 M=(1-\epsilon)M_0+\epsilon(1-\epsilon)vv^T
 \quad\text{satisfies}\quad F M F^T=C(x)
$$
by the covariance formula for a mixture. It is positive definite
with every entry strictly positive.

As the cube is connected, $F$ maps onto the zero-sum subspace.
Choose a linear right inverse $J$ there and extend it linearly
to the ambient space. Then
$$
 M(y)=M+J(C(y)-C(x))J^T
$$
gives the desired identity since the columns and rows of the
covariance difference have sum zero. It stays positive definite
and entrywise positive near $x$.

Even the stronger Gram assertion follows. Factor $M=UU^T$
using the displayed sums of squares. All columns of $U$ are
nonnegative and the last is strictly positive. Rotate it in
turn against each other column, adding a small positive multiple
of it to the other column while keeping the last strictly positive.
These plane rotations preserve $UU^T$. After finitely many steps
$U$ is strictly positive. Now $M(y)^{1/2}M^{-1/2}U$ is also
strictly positive near $x$ by continuity, and gives the required
factorization. Intersect this neighborhood with the one from
the strict probabilistic inequality.

This refutes the sufficiency conjecture. It leaves the necessary
matrix condition intact. The separate exactly-one question in
Conjecture 5.5.2 needs a different argument.
