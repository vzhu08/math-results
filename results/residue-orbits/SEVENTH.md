# The last infinite index for a given square class

**Vincent Zhu** · Research direction · 14 December 2026

GPT-6.3 Astra contributed the proof, comparison and checks.

Call a pair admissible if $P>0$, $Q\ne0$, $P^2>4Q$ and $P,Q$
are coprime odd integers. Use $U_{j+2}=P U_{j+1}-Q U_j$ with
$U_0=0,U_1=1$. Fix a positive squarefree $d$.

**Dichotomy.** At each index $1\le m\le7$, if $U_m=d y^2$ for
one admissible pair, it holds for infinitely many. In contrast
there are only finitely many admissible triples $(m,P,Q)$ in
this class with $m\ge8$, by the [uniform bound](INDICES.md)
and Bremner–Tzanakis. The seventh term $U_7(1,-1)=13$ gives an
example at the boundary.

At index seven we also obtain a counting law for each such $d$
and a universal distribution for the parameter ratio. Counting
the different classes visible at a given height is a
[separate question](SIEVE.md).

## Indices below seven

At $m=1,2$ vary $Q$ at fixed $P$. At $m=3,4$ the terms are
$P^2-Q,P(P^2-2Q)$. Multiply $P^2-Q$ or $P^2-2Q$ respectively
by $a^2$ with $a$ a growing positive integer congruent to 1
modulo $4P$, then solve for the new $Q$. This preserves the
class, parity and coprimality, with $Q$ eventually negative.

For $m=5$, complete the square to get

$$
(3P^2-2Q)^2-d(2y)^2=5P^4.
$$

Here $d>1$ by [the square list for odd parameters](INDICES.md).
For $m=6$, $U_6=P(P^2-Q)(P^2-3Q)$ and

$$
\big(P(2P^2-3Q)\big)^2-3Pd y^2=P^6 .
$$

If $d$ is even, $3Pd$ is nonsquare. If $d$ is odd there is
a direct construction for **every** such class, allowing $P$
to vary. For odd $k>0$ put $t=dk^2$ and

$$
P=3t,\quad a=(3t^2+1)/2,\quad b=(3t^2-1)/2,\quad Q=P^2-2a^2 .
$$

Then $a^2-b^2=3t^2$, so $P^2-3Q=6b^2$. Thus
$U_6=d(6kab)^2$. Both parameters are odd, $\gcd(P,a)=1$
and $Q$ is eventually negative. This separate case matters
because the coefficient $3Pd$ can be square, for example at
$(P,Q)=(3,1)$ with $d=1$.

In both nonsquare norm cases ($m=5$, or $m=6$ and even $d$),
one can keep $P$ fixed. Take positive coordinates and multiply by
powers of a positive Pell unit greater than 1 of norm 1, in
$\mathbb Z[\sqrt d]$ or $\mathbb Z[\sqrt{3Pd}]$ respectively.
A positive power is 1 modulo $12P^2$ by finiteness of the group
of units of the quotient ring. Use its powers to preserve the
coordinate residues. Thus $y$ stays integral and the new $Q$
is integral and congruent to the old one modulo $2P$. The
first coordinate tends to infinity, making $Q$ negative.

## The seventh term and its twists

Write $s=Q/P^2$. We have

$$
F(P,Q)=U_7=P^6 f(s),\qquad
f(s)=1-5s+6s^2-s^3=(2-s)^3-7(2-s)+7 .
$$

The equation $d u^2=f(s)$ with $u=y/P^3$ identifies the affine
curve with

$$
E_d:\quad Y^2=X^3-7d^2X+7d^3,\qquad
X=d(2-s),\quad Y=d^2 u .
$$

For $d=1$ and unrestricted parity and discriminant,
[Bremner and Tzanakis, §2](https://www.math.uoc.gr/~tzanakis/Papers/jntsub_50706.pdf#page=3)
already give the elliptic parametrization, rank and generator.

Suppose now that an admissible representation exists. Every prime
$p\mid d$ is 7 or $\pm1\bmod7$ by the rank restrictions in
[the index proof](INDICES.md), since its rank is 7. In particular
$2,5,11\nmid d$. There is no rational torsion on $E_d$.
Indeed it has good reduction at 5 and 11, as the untwisted
cubic has discriminant 49. The point counts for $E_1$ are 5
and 13 respectively by direct enumeration. For the twists they
are in $\{5,7\}$ and $\{13,11\}$ respectively by the quadratic
character sum. These orders are coprime. Prime-to-residue-
characteristic torsion injects at each good prime, and 5 and
11 are each excluded by the other reduction. Thus our seed is
of infinite order.

The exact conditions on a rational point in the affine chart are

$$
s<1/4,\qquad s\in\mathbb Z_2^\times,\qquad
s\in\mathbb Z_p\quad (p\mid d).
\tag{1}
$$

Indeed at a prime of negative valuation of $s$ the valuation of
$f(s)$ is $3v_p(s)$. This cannot be even at a prime of $d$,
whereas our initial parameters give an even denominator exponent.
Conversely, (1) forces all denominator exponents even by the same
calculation outside $2d$. Write the reduced fraction $s=Q/P^2$
with $P>0$. Both entries are odd, and $d(P^3u)^2$ is integral.
As $d$ is squarefree, $P^3u$ is integral too. There are exactly
two points per admissible pair, interchanged by inversion.

## A logarithmic counting law

Let $r$ be the rank of $E_d(\mathbb Q)$, which is at least one
here. As $H\to\infty$ the number of admissible pairs with
$F(P,Q)=d y^2\le H$ is

$$
(C_d+o(1))(\log H)^{r/2},\qquad C_d>0.
$$

Within this set the ratios converge in distribution to the
probability measure on $(-\infty,1/4)$ proportional to

$$
\frac{ds}{\sqrt{f(s)}} .
$$

In particular they are dense there, even on the positive side.
Here are details giving the constant. We use the standard
reduction, Mordell–Weil and height results in
[Milne, Elliptic Curves](https://jmilne.org/math/Books/EC2.pdf),
especially [the height comparison and quadratic form](https://jmilne.org/math/Books/EC2.pdf#page=128).

The real restriction in (1) cuts out a pair of arcs $I$ on the
identity component, which is a circle. Indeed $f(1/4)=7/64$
and $f$ is strictly decreasing on this half-line, so the two
branches extend to infinity. Normalized Haar measure $\mu$ is
proportional to $|dX/Y|$, giving the stated density when
conditioned on $I$ and projected to $s$.

The finite-place sets in (1) are clopen in the compact local
groups. They avoid a neighborhood of infinity. Each is preserved
by an open subgroup of finite index. To see this take a small
identity neighborhood preserving membership by compactness and
continuity, then take the subgroup it generates. Hence there is
a subgroup of index $M$ in $\Gamma=E_d(\mathbb Q)\cong\mathbb Z^r$
lying in the real identity component such that membership in
the finite-place sets is constant on each coset. Let $b\ge1$
be the number of cosets satisfying those local conditions and
contained in the real identity component.

On this half-line $f(s)\asymp \max(1,|s|)^3$, so uniformly here

$$
\log F=3\log\max(P^2,|Q|)+O(1)=6\widehat h+O_d(1).
$$

We normalize the positive definite canonical height to half the
logarithmic $X$-height up to a bounded error. Let $R$ be the
determinant of its quadratic form in a basis of $\Gamma$ and
$v_r$ the volume of the Euclidean unit ball. In each of the $b$
cosets the ellipsoid $\widehat h\le(\log H+O_d(1))/6$ has

$$
(1+o(1))\frac{v_r(\log H)^{r/2}}{M\,6^{r/2}\sqrt R}
$$

points by lattice counting. Their real images equidistribute on
the circle. Indeed translation by a fixed nonzero subgroup element
changes only a vanishing proportion of each lattice sample by
the boundary estimate for a dilating ellipsoid. Its real image
has infinite order. For any nontrivial circle character this
translation therefore multiplies the average by a fixed scalar
different from 1, while changing it by $o(1)$. Apply the Weyl
criterion, sandwich between the two height cutoffs, and divide
by two for the signs. This gives

$$
C_d=\frac{b\,\mu(I)\,v_r}{2M\,6^{r/2}\sqrt R}.
$$

Restricting to subintervals gives the asserted distribution.
The proof is conditional only on the existence of a seed in
the specified class. It supplies no test of positive rank for
an arbitrary twist and no uniform estimate in $d$.

We believe the distribution law for each represented class in
this family is new. See the [comparison](../../PRIOR-WORK.md#seventh-term-counts).
