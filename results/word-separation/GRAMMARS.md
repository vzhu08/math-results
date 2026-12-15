# Separating two words built by repeated substitutions

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the proof and code. Two additional AI sessions assessed the argument. [Prior work](../../PRIOR-WORK.md#shared-substitutions) · [Earlier criterion](CFG.md)

This is a partial result for
[Shallit's second problem, slide 19](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=19).
For distinct binary words of length $n$, minimize the number of
productions in a grammar accepting exactly one of them. We use Chomsky
normal form, with rules $A\to BC$ or $A\to a$. The worst case over
**all** pairs remains open in this work.

Start with the ordered pair $(0,1)$. At each stage build two new words,
each a nonempty concatenation of copies of the old pair $A,B$ in any
order. Assume each recipe over the two **names** is a concatenation
of at most $s$ periodic pieces, each having a period at most $D$.
Partial periods at the end are allowed. The number of stages and
the number of repeats are unrestricted.

**Theorem.** If the final words are distinct and both have length $n$,
they can be separated with
$$
O(\log(sD+1)+\log\log(n+2))
$$
productions. For $s\ge3$, $D\ge1$ and $sD\le(\log(n+2))^C$ with
fixed $C>0$, the worst case in this class is
$\Theta_C(\log\log n)$. Already pairs with a single 1 in each word
require this many productions in the worst case.

## An order of vanishing that adds

Put $P_A(z)=\sum_{i=0}^{a-1}A_i z^i$ where $a=|A|$, and similarly
for $B$. Give $A$ the row $(P_A,1-z^a)$ and $B$ the second row of
a two by two matrix. A stage multiplies this matrix on the left by
$M$, whose entry for a recipe and an old name is the sum of $z^e$
over its uses of that name, with $e$ the total **expanded** length
preceding the use. This follows by concatenation in the first column
and telescoping in the second.

The initial determinant is $-(1-z)$ and the final determinant is
$(1-z^n)(P_x-P_y)$. In particular every stage determinant is nonzero.
Taking root multiplicities at 1 gives
$$
t=\operatorname{ord}_1(P_x-P_y)=\sum_M\operatorname{ord}_1\det M .
$$
If a stage contributes positive order, the two rows of name counts
are proportional. Both names occur somewhere by nonvanishing, so
both occur in each row. Hence the product of the two lengths grows
from $ab$ to at least $(a+b)^2\ge4ab$. At all other stages the product
cannot decrease since one of the two determinant terms is nonzero.
Thus at most $\log_2 n$ stages contribute.

For a single stage choose a period $p$ for each piece, at most the
length of the piece. Its expanded length is $\ell=ua+vb$ where
$u+v=p$. Let $H$ be the product of $1-z^\ell$ over all the pieces in
both recipes, once per piece. Multiplying the contribution from one
piece by its own factor leaves at most $2p$ terms, because equal names
$p$ positions apart have offsets differing by $\ell$. The product of
all remaining factors has at most $(2sD+1)^2$ exponents, each of the
form $ia+jb$ with $0\le i,j\le2sD$. Hence each entry of $HM$ has
at most $K=2sD(2sD+1)^2$ terms and its determinant at most $2K^2$.
A polynomial with $k$ nonzero terms has order at 1 below $k$.
Otherwise applying $(z\,d/dz)^j$ for $0\le j<k$ and evaluating at 1
would give an invertible Vandermonde system with a nonzero null vector.
Since $\det(HM)=H^2\det M$, we have $t\le 2K^2\log_2 n$.

## From multiplicity to a grammar

For any two distinct equal-length words, let $c$ be the first nonzero
Taylor coefficient of $P_x-P_y$ at 1. Then $1\le |c|\le n^{t+1}$.
Equality of the one-counts in every residue modulo $d$ means that
$z^d-1$ divides the difference in $\mathbb Z[z]$. This would imply
$d\mid c$ by the linear Taylor coefficient of $z^d-1$. For $t=0$
use $d=1$ directly. Since $\operatorname{lcm}(1,\ldots,m)\ge2^m/(m+1)$,
some $d=O((t+1)\log(n+2))$ and residue $r$ give unequal counts.
Indeed every binomial coefficient of order $m$ divides that lcm,
as each summand in the prime valuation by factorials is zero or one.
The same lcm bound supplies $q=O(\log(n+2))$ distinguishing the counts
modulo $q$.

Skip $r$ arbitrary bits, $0\le r<d$, $r<n$. Reserve a final block
of length $1+((n-r-1)\bmod d)$ with first bit fixed to its value in
$x$. Classify intervening full blocks of length $d$ by their first
bit as $Z$ or $U$. Require their sequence to be in
$$
(Z^*U)^h\big((Z^*U)^q\big)^* Z^* ,
$$
where $0\le h<q$ is the count of $U$ in $x$ modulo $q$. Length forces
alignment. The other word either fails the final test or has a
different residue among the full blocks.

Fixed wildcard lengths and powers use binary doubling and addition.
Make $Z^*U$ as $U$ or $Z^+U$ and a positive closure by adding
$T\to TT$ to a copy of the base alternatives. Omit empty factors
and expand the bounded number of optional factors at the final join,
which always has the reserved block. Inline the bounded alternatives
for each remaining unit reference and binarize. This takes
$O(\log(d+1)+\log(q+1))$ productions. A fresh start symbol can copy
the start alternatives if required.

## A fixed pair defeating every small grammar

Write $W_j=0^j1\,0^{N-j}$ with $N=n-1$. The following argument uses
the typed tree idea in [PPL146, section 4](https://github.com/nil-commits/Arithmetica4/blob/7761646c406726d6cff80b04037c7420577545fa/RHDirect/PPL146_Partial.lean).
Its single-position detector must reject **all** other positions.
Here we specify the same **two** positions for every grammar before
looking at its parse tree.

Suppose a grammar has at most $p$ productions, $p\ge1$. In a parse
tree of $W_j$ give each node its variable and its location relative
to the unique 1 (left, containing it, right). At most $3p$ types
appear. Mark one node of each present type. A cut replaces a subtree
by a proper descendant of the same type, deleting no marks.
The removed context adds some nonnegative pair $(a,b)$ of zeros to
the left and right counts, with $a+b>0$.

Set $M=2^{12p+6}$. We can cut down to a tree with at most $M$ leaves
using cuts with $a+b\le M$. To see this, first bound an irreducible
subtree. An entirely unmarked one has at most $2^{3p}$ leaves by
nonrepetition on each path. Otherwise take the skeleton of paths
to marks. There are at most $6p$ marked or branching nodes in it,
since leaves are marked. The remaining unary chains each have at most
$3p$ nodes by nonrepetition, and there are at most $12p+1$ chains.
Thus the skeleton has at most $6p+(12p+1)3p$ nodes. Each contributes
at most two unmarked subtrees or a leaf, so the total leaves are at
most $2(6p+(12p+1)3p)2^{3p}<M/2$. Now always choose a cut with
deepest possible top node. Its two children are irreducible, proving
the asserted bound. All marked types survive, so **any** multiplicities
of the removed contexts can be inserted independently at their
marked types. Insertion keeps the old marked node inside the hole
and preserves types.

Let $p=\lfloor(\log_2\log_2 N)/100\rfloor$ for sufficiently large $N$,
$H=\operatorname{lcm}(1,\ldots,M^2)$, $j=\lfloor\sqrt N\rfloor$.
We have $M=(\log N)^{0.12+o(1)}$ and $H\le (M^2)^{M^2}=N^{o(1)}$.
Consider a parse at **either** $j$ or $j+H$. Among its cuts some
vector $(a,b)$ with $a>0$ occurs at least $2MH$ times. Otherwise
the left count is at most $M+(M+1)^2 2M^2 H=N^{o(1)}$.
Some pure right vector $(0,c)$ also occurs at least $2MH$ times.
Indeed cuts with $a>0$ add at most $M$ times the left count on the
right, which together with that same small error is $o(N)$.

As $ac\mid H$, the change
$$
\frac H a(a,b)-\frac{H(a+b)}{ac}(0,c)=(H,-H)
$$
is integral. Both coefficients in absolute value are at most $2MH$.
We can make this change or its negative using the two large
multiplicities. The grammar therefore accepts both positions whenever
it accepts either. Yet a single stage with three constant pieces per
recipe produces this pair. This proves the lower bound.

## Why the simplest pattern count can fail

There are arbitrarily long pairs agreeing on every window count
in every start residue for lengths and moduli up to
$B=\exp(\omega(\log n/\log\log n))$. Even the least frequent observed
window in its residue then has $n^{1-o(1)}$ copies. Here we mean
**occurrence** counts, allowing overlaps.

Take $m$ large, $L=2^m$, $B=2^{\lfloor m/\sqrt{\log_2 m}\rfloor}$
and $n=LB$. In a binary word of length $L$ prescribe the first
four segments of length $L/8$ to be constant 0, constant 1, alternating
from 0 and alternating from 1, respectively. Fix the final bit to 0.
Record the counts of adjacent ordered pairs in each start residue
modulo every $d\le B$, ignoring the last position as a start.
There are at most $(L+1)^{4\sum_{d\le B}d}=2^{o(L)}$ records, so two
different words among $2^{L/2-1}$ choices agree.

Expand each bit to a length-$B$ tile by iterating $0\mapsto01$,
$1\mapsto10$. For an offset $j$ in any nonfinal tile $i$, the
window of length at most $B$ at $iB+j$ depends only on the two
neighboring names and $j$. The start residue is determined by $i$
modulo $d$ and $j$. Final-tile windows coincide. Every ordered pair
occurs $\Omega(L/d)$ times in each outer residue within the prescribed
segments, since the two alternating segments cover both parities for
even $d$ and each covers both parities repeatedly for odd $d$.
For a final-tile window repeat its offset in any nonfinal tile of
the same name and outer residue. Thus even the rarest such count is
at least a constant times $L/B=n^{1-o(1)}$. Each expanded word has
at most $8h$ factors of length $h\le B$ since it also splits into
tiles of the smallest power-of-two length at least $h$.

The outer words were freely chosen. They need not admit the small
shared recipes in the theorem. The example only obstructs a strategy
using these local counts. A test of the order of the occurrences
could distinguish the words.

## Checks

Run `python -B substitutions.py` with Python 3.8 or later and assertions
enabled. An independent CYK parser checks the actual rules on 5,334
ordered pairs through length six, 500 equal-block substitutions and
250 trials allowing unequal block lengths with a final exchange.
The randomized trials use a fixed seed and check multiplicities
directly. The proof, including the lower bound, is written. No Lean
verification of this theorem is claimed.
