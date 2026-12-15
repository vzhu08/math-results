# Order and degree together for A110128

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#absolute-gap-permutations) · [Study index](../../VERIFY.md#december-15-studies)

The [minimum-order proof](MINIMAL.md) fixes the left boundary. [Mapika](https://github.com/Mapika/open-math-agents/blob/93a2a9d0201ab94e5f5265dd0b4cba918f9d3863/Kauers.tex) used order 82 and degree 5, and [earlier notes](https://github.com/Mapika/open-math-agents/blob/d4f9869a693d5ea147ba91dbf15beef00efa2141/operator.md) give order 33 and degree 10. Here we determine the whole boundary and the dimension of every space inside it.

## Theorem

For nonnegative integers $r,d$, a nonzero homogeneous polynomial
recurrence for $b_n$ of order at most $r$ and degree at most $d$
exists if and only if
$$
r\ge24,\quad d\ge5,\quad
\big((r-23)(d-4)\ge60\ \text{or}\ (r,d)=(82,5)\big).
$$
The last alternative is an exception to the product condition.
Coefficients may be complex. Every eventual recurrence holds already
at every $n\ge0$. In particular the optimal orders for degrees 5, 6,
10 and 64 are 82, 53, 33 and 24.

### Why finite obstructions suffice

Use the rational rows $V_k$ of [the minimum-order proof](MINIMAL.md)
with $B=V_0Y$. Order at least 24 was proved there. Degree at least 5
follows because the first five rows are independent modulo $e_6$.
At infinity the six entries of every $V_k$ are $O(t^{w_j})$ with
$$
w=(-1,1,-1,-1,-1,-1).
$$
Check this for the starting row. The Euler derivative preserves
these bounds and $M_{ij}=O(t^{w_j-w_i})$ by section 3 of the
[original argument](README.md), so induction applies. The scalar
polynomial $p$ of the row identity is thus $O(t^{r-1})$ from its
sixth column. As a result the coefficients from $t^r$ on vanish.
These are precisely the recurrence windows at $n\ge0$.

For each indicated pair take $N=(r+1)(d+1)$ and form the matrix
$$
C_{n,(j,k)}=n^k b_{n+j},\qquad 1\le n\le N,\quad
0\le j\le r,\quad 0\le k\le d,
$$
with columns in lexicographic order. The determinants modulo 65521
are as follows.

| $r$ | $d$ | residue | $r$ | $d$ | residue |
| --- | --- | --- | --- | --- | --- |
| 24 | 63 | 51494 | 31 | 11 | 19561 |
| 25 | 33 | 31639 | 32 | 10 | 64506 |
| 26 | 23 | 46428 | 34 | 9 | 20550 |
| 27 | 18 | 61925 | 37 | 8 | 35585 |
| 28 | 15 | 6629 | 42 | 7 | 48178 |
| 29 | 13 | 14985 | 52 | 6 | 55081 |
| 30 | 12 | 20113 | 81 | 5 | 45483 |

All are nonzero, excluding every pair in the table and every
coordinatewise smaller pair. This covers the entire forbidden region
with $r\ge24,d\ge5$. Indeed for $d=5$ the last exclusion is 81.
For $6\le d\le63$ the last order to exclude is
$23+\lfloor59/(d-4)\rfloor$. Keep just the largest degree for each
distinct order.

### Producing the recurrences

It suffices to treat $5\le d\le63$, since the proved Kauers
recurrence supplies all larger degrees. Let $R=r-23$, and write
$L_i$ for the polynomial row of length $r+1$ obtained by inserting
$P_0(n+i),\ldots,P_{24}(n+i)$ beginning in position $i$, with zeros
elsewhere, $0\le i<R$. These are independent over $\mathbb Q(n)$ by
their different leftmost nonzero entries. Set $g=P_{24}(n+1)$.
For the actual operator the following identities hold.
$$
\deg g=59,\quad \gcd(g,P_{24})=1\ \text{over }\mathbb Q[n],
\quad P_{23}(n+1)L_0=P_{24}(n)L_1\pmod g.
$$
The congruence uses the first 26 columns and is applied to adjacent
shifts. Translated by $i$ it gives a choice, for any polynomial $v_i$
of degree less than 59, of a unique $u_i$ of degree less than 59 with
$$
u_i\equiv-v_i P_{23}(n+i+1)/P_{24}(n+i)\pmod {g(n+i)}.
$$
Therefore
$$
\sum_{i=0}^{R-2}\frac{u_i L_i+v_i L_{i+1}}{g(n+i)}
=\sum_{i=0}^{R-1} f_i L_i
$$
is a polynomial row. It is an eventual recurrence by construction.
The map from the $v_i$ to this row is injective. In a zero row all
$f_i$ vanish. The last is $v_{R-2}/g(n+R-2)$, forcing $v_{R-2}=0$
and then $u_{R-2}=0$. Descend in the same way.

Each $f_i$ is already $O(1/n)$ at infinity. Kill the first $63-d$
inverse powers in each $f_i$, so that all $f_i=O(n^{d-64})$. The row
then has degree at most $d$. The remaining dimension is at least
$$
59(R-1)-(63-d)R=R(d-4)-59.
$$
It is positive whenever the stated product is at least 60. The
earlier argument at infinity extends the resulting identity even
to indices where a rational multiplier could have a pole.

### The exceptional pair

Here is an independent way to obtain Mapika's order-82 operator.
Clear the rational rows by $W_i=D^{i+1}V_i$ for $0\le i\le5$, using
$D$ from section 4. Let $c_i$ be $(-1)^i$ times the determinant of
the first five columns of the rows $W_0,\ldots,W_5$ with row $i$
omitted. The row $\sum c_i W_i$ vanishes in the first five columns.
Hence
$$
\sum_{i=0}^5 c_i D^{i+1}\theta^i B=\sum_{i=0}^5 c_i W_{i,6}.
$$
Divide the six multiplying polynomials and the forcing polynomial
by their joint gcd. The computed maximum multiplier degree is 82
and the forcing degree is 80. Equating coefficients from $t^{82}$
onward gives the claimed recurrence of degree five. The five powers
above the constant and the constant term are all allowed for each
shift. With sign chosen so the coefficient at the last shift is
$-576$, the 83 coefficient lists have the same digest upon serialization
with [Mapika's data](https://github.com/Mapika/open-math-agents/blob/93a2a9d0201ab94e5f5265dd0b4cba918f9d3863/operator82.json)
using SHA256. We use the computed degrees, independently of that hash.

In fact, for degree at most 5 and order at most $r\ge82$ the
space of recurrences has dimension $r-81$. The first five rows
are independent modulo $e_6$, so any other tuple of six coefficients
and a forcing term is proportional over $\mathbb C(t)$ to the
primitive tuple. Its joint gcd is one, so the multiplier must be
a polynomial, necessarily of degree at most $r-82$. All such
multipliers work since the forcing then has degree at most $r-2$.
The correspondence is injective in both directions by extracting
$[t^{r-j}]$ and translating the Euler variable by $j$. This also
gives a second exclusion of $(81,5)$.

### Dimension for every order and degree

Let $H(r,d)$ be the complex dimension of this space of recurrences.
Together with the zero cases and the degree-5 formula above, the
following gives all dimensions. For $r\ge24$ and $d\ge6$,
$$
H(r,d)=\max(0,(r-23)(d-4)-59).
$$
For $d\le63$ the construction gives the lower bound. If $d\ge64$,
use all the proper fractions and add to each $f_i$ an arbitrary
polynomial of degree at most $d-64$. Proper fractions and polynomials
intersect trivially. When $R=1$ the adjacent sum is empty. This gives $59(R-1)+R(d-63)$ parameters, as needed.

The increment when $d$ increases by one is at most $r-23$. In fact
the coefficient vectors of $n^d$ in the $Q_j$ have dimension at most
the rank over $\mathbb C(n)$ of the recurrence rows. Independent
leading vectors give a nonzero leading minor. Projection to columns
24 through $r$ is injective on that rational span, because clearing
denominators of a nonzero kernel element would give a recurrence
of order less than 24. Taking the leading vectors has kernel exactly
the previous degree space.

Similarly the increment when $r$ increases by one is at most $d-4$.
Take the coefficient of $t^r$ in the vector $(a_0,\ldots,a_d)$ of
the Euler identity. Its kernel consists of the recurrences with
$Q_0=0$, identified by reindexing and translating $n$ with the space
for order at most $r-1$. Explicitly, take $Q'_j(m)=Q_{j+1}(m-1)$.
The shifted recurrence holds eventually and hence at zero by the argument at infinity.
The rank over $\mathbb C(t)$ of these
polynomial rows is at most $d-4$ because the first five $V_k$ are
independent modulo $e_6$. This again bounds the dimension of the
leading vectors.

Thus equality at a pair of positive predicted dimension propagates
to every coordinatewise larger pair. For $(24,64)$ use the increment
from $(24,63)$. At every other minimal pair in this range take the
matrix $C$ above, set $h=(r-23)(d-4)-59$, remove the $h$ columns
$(j,d)$ for $0\le j<h$ and take the first $N-h$ rows. In ascending
order of $r$ the results are

| $r$ | $d$ | residue | $r$ | $d$ | residue |
| --- | --- | --- | --- | --- | --- |
| 25 | 34 | 46427 | 32 | 11 | 63915 |
| 26 | 24 | 47086 | 33 | 10 | 20008 |
| 27 | 19 | 19863 | 35 | 9 | 49665 |
| 28 | 16 | 27105 | 38 | 8 | 54476 |
| 29 | 14 | 18116 | 43 | 7 | 26154 |
| 30 | 13 | 2538 | 53 | 6 | 54358 |
| 31 | 12 | 3614 |  |  |  |

Each nonzero minor bounds the dimension by $h$. The minimal pairs
are obtained by retaining the smallest degree at each distinct order
$23+\lceil60/(d-4)\rceil$ for $6\le d\le64$. This proves the formula.

## Reproduction

Run `python -B curve.py path/to/directory` with
the inputs of section 4, SymPy 1.14 and python-flint 0.8.
[The script](curve.py) tests the adjacent congruence, the rational
bounds at infinity and all 27 determinants using the first 1,625
terms of the system alone. It derives the exceptional relation from
the six rows without reading either prior operator in that part.
This is a computer-assisted extension of [the alternative proof](README.md). An independent AI review checked the dimension increments and the boundary cases. The determinant computations use integer terms, so nonzero modular minors give lower bounds on rank over the complex numbers. There is no Lean verification of this classification.
