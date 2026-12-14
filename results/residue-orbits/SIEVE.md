# Counting the square classes of the seventh Lucas term

**Vincent Zhu** · Research direction · 14 December 2026

GPT-6.3 Astra contributed the proof, literature comparison and tests.

Use the admissible pairs and $F(P,Q)=P^6 f(Q/P^2)$ of
[the recurrence theorem](SEVENTH.md). Thus $P>0$, $Q<P^2/4$
and both parameters are odd and coprime. Write

$$
F(P,Q)=d u^2,\qquad d=\operatorname{sf}(F(P,Q)),\quad u>0.
$$

Each such $d$ occurs infinitely often. We count **different**
$d$ admitting at least one representation in a specified range.

Let $A$ be the area of the region
$\mathcal R=\{(x,z):x>0,\ z<x^2/4,\ F(x,z)\le1\}$. It is
bounded, since $F(x,z)\asymp\max(x^2,|z|)^3$ there. Substitution
$z=x^2s$ gives $A=\frac13\int_{-\infty}^{1/4} f(s)^{-1/2}\,ds$.
Put $C=2A/\pi^2$ and

$$
\rho_p=\begin{cases}3 & p\equiv\pm1\bmod7,\\0 &\text{otherwise},\end{cases}
\qquad
c=C\prod_p\left(1-\frac{\rho_p}{p(p+1)}\right)>0.
$$

**Theorem.** For every $\epsilon>0$, the following counts hold.

- The number of distinct squarefree **values** of $F$ up to $X$
  is $c\sqrt X+O_\epsilon(X^{4/9+\epsilon})$.
- The number of distinct squarefree **parts** visible with $F\le X$
  is $C\sqrt X+O_\epsilon(X^{10/21+\epsilon})$.
- For fixed $0<\theta<1/40$, the number of distinct $d\le X$
  visible with $u\le X^\theta$ is
  $c K\theta\sqrt X\log X+O_\theta(\sqrt X)$ with an explicit
  $K>0$ below. In particular the number of recurring classes
  $d\le X$ is $\gg\sqrt X\log X$ without a height restriction.

We do not obtain an asymptotic for the last count with arbitrary
$u$. Our pairs correspond to a specified real arc and a **square
denominator** on quadratic twists. Arbitrary rational points
on such twists need not have this denominator. Compare
[Petit, Theorem 1](https://arxiv.org/pdf/2004.02500v3#page=3),
which counts twists by minimum canonical height in a different
range. See also [Stewart and Xiao](https://arxiv.org/abs/1612.00487)
on power-free values of binary forms. Here one coordinate of
the underlying homogeneous cubic is constrained to be a square.

## Local counts

Work first with $F\le Y^6$, $Y\ge2$. The region is
$\mathcal R$ dilated by $Y,Y^2$. For any integer $j\ge1$
let $N_j(Y)$ count admissible pairs with $j^2\mid F$. Then

$$
N_j(Y)=CY^3 a(j)+O_\epsilon\big(j^\epsilon(Y^2/j^2+Y)\log(2Y)\big),
\qquad
a(j)=j^{-2}\prod_{p\mid j}\frac{p\rho_p}{p+1}.
\tag{1}
$$

An even $j$ gives zero. If $p\mid P$, then $F\equiv-Q^3\bmod p$
is nonzero modulo $p$. Otherwise the test is that $Q/P^2$ be a
root of $f$ modulo the indicated prime power. For $p\ne7$ the
cubic has discriminant 49. Its roots in the algebraic closure
are $\zeta/(1+\zeta)^2$ for nontrivial seventh roots of unity,
paired by inversion. Indeed the characteristic roots of the
recurrence at this ratio can be taken as $\zeta/(1+\zeta)$ and
$1/(1+\zeta)$. Frobenius fixes such a pair precisely for
$p\equiv\pm1\bmod7$. The roots lift uniquely. At 7 the only
root modulo 7 is 2 and $f(2+7t)\equiv7\bmod49$. Thus the number
of roots modulo $j^2$ is $\rho(j)=\prod_{p\mid j}\rho_p$.

For odd $j$, impose coprimality by summing $\mu(h)$ for common
divisors $h\ll Y$ prime to $2j$, taking $P$ prime to $j$.
Write $w(x)$ for the length of the vertical slice of $\mathcal R$.
The slice is an interval by monotonicity of $f$. Its length has
bounded variation, since it is bounded and semialgebraic. At
fixed odd $P$ divisible by $h$ and prime to $j$, the count of
odd $Q$ divisible by $h$ is

$$
\rho(j)\left(\frac{Y^2 w(P/Y)}{2h j^2}+O(1)\right)
$$

by the Chinese remainder theorem. Over those $P$, the sum of
$w(P/Y)$ is $AY\varphi(j)/(2hj)+O(\tau(j))$ by inclusion and
exclusion on $j$ and the bounded variation estimate for each
progression. There are $O(Y/h)$ terms. Sum over $h$ and extend
the main term to infinity at cost $O(\rho(j)Y^2/j^2)$.
Using $\prod_{p>2}(1-p^{-2})=8/\pi^2$ gives (1), with the
usual divisor bound. We may decrease $\epsilon$ at intermediate
steps to absorb divisor and logarithmic factors.

## Large square divisors

For $1\le T\le Y^{1/3}$ the number of inputs with $u>T$ is

$$
\ll_\epsilon Y^\epsilon(Y^3/T+Y^{8/3}).
\tag{2}
$$

If all prime factors of $u$ are at most $T$, multiply them
with multiplicity until obtaining $T<j\le T^2$. Sum (1) over
this interval. Otherwise $p^2\mid F$ for a prime $p>T$.
For $p\le Y^{5/3}$ the direct bound $O(Y^3/p^2+Y)$ per prime
follows by counting at fixed $P$.

For $Y^{5/3}<p\le Y^{8/3}$, sort the vectors $(P^2,Q)$ by
their root modulo $p^2$. Within a root, determinants are
divisible by $p^2$. These are primitive vectors with positive
first coordinate. Distinct ones are nonparallel, so the angular
separation is at least a constant times $p^2/Y^4$. This gives
$O(1+Y^4/p^2)$ per prime, again enough on summing.

For $p>Y^{8/3}$, fix $P$ and $k=F/p^2\le Y^{2/3}$.
The equation $F(P,Q)=k p^2$ in $(Q,p)$ is an absolutely
irreducible cubic since the cubic polynomial in $Q$ is not a
square even over $\mathbb C(Q)$. It lies within a box of side
$O(Y^3)$ for the points in question. By
[Pila's uniform plane curve bound](https://people.maths.ox.ac.uk/pila/alcurves.pdf#page=1)
there are $O_\epsilon(Y^{1+\epsilon})$ integral points per
choice of $P,k$. This proves (2).

For **exact** square part $u^2$, Möbius inversion gives the count

$$
\sum_{j\ge1}\mu(j) N_{uj}(Y)
=c Y^3\lambda(u)/u^2+O_\epsilon(Y^{8/3+\epsilon}),\qquad
\lambda(u)=\prod_{p\mid u}\frac{\rho_p(p^2-1)}{p^2+p-\rho_p}.
\tag{3}
$$

Here $1\le u\le Y^3$. Truncate at $j=Y^{1/3}$. For each lost
input the total weight in absolute value is bounded by
$\tau(F)$ and its square part has square root greater than
$Y^{1/3}$. Apply (2). Sum the errors in (1) and extend the
absolutely convergent main sum using $a(uj)\ll_\epsilon
(uj)^{-2+\epsilon}$. The factors of $a$ at $p\mid u$ contribute
$1-p^{-2}$ instead of $1-a(p)$ in the Möbius product. This
gives (3).

## Multiple representations

Among pairs with $F\le Y^6$ and $u\le T\le Y^{1/3}$, the number
of ordered collisions of **different** inputs having the same
squarefree part is

$$
\ll_\epsilon Y^{8/3+\epsilon} T^{4/3}.
\tag{4}
$$

Fix $P,R,u,v$ for two inputs $(P,Q),(R,S)$, so that

$$
v^2 F(P,Q)=u^2 F(R,S).
$$

In the centered coordinates $z=2P^2-Q$, $w=2R^2-S$, the two
cubics are $z^3-7P^4z+7P^6$ and $w^3-7R^4w+7R^6$. If the
equation is reducible over $\mathbb C$, there is a line,
necessarily $w=\alpha z+\beta$ with $\alpha\ne0$. Comparing
quadratic terms gives $\beta=0$, hence $v^2P^6=u^2R^6$ by
the constants. But then $f(Q/P^2)=f(S/R^2)$, so the two ratios
are equal by monotonicity. Reduced fractions with positive
denominators force identical inputs. Thus for a genuine collision
the curve is absolutely irreducible.

There are $O_\epsilon(Y^\epsilon)$ possible residue pairs for
$Q,S$ modulo $u^2,v^2$ respectively. In each pair translate and
divide the two coordinates by the respective moduli. This
preserves absolute irreducibility and places the integral
points in a square of side $O(Y^2/\min(u,v)^2)$. Apply Pila
again. Summing the resulting bound over $O(Y^2)$ choices of
$P,R$ and using
$\sum_{u,v\le T}\min(u,v)^{-2/3}\ll T^{4/3}$ proves (4).

Take $Y=X^{1/6}$. Equations (3) and (4) at $u=T=1$ give the
first assertion. For the second, count all inputs by (1) with
$j=1$. Subtract at most the number of inputs with $u>T$ and
the number of collisions for $u\le T$. Setting $T=Y^{1/7}$
in (2) and (4) gives the error $O_\epsilon(Y^{20/7+\epsilon})$.

## Summing over heights

For each $u\le T=X^\theta$ take $Y=X^{1/6}u^{1/3}$ in (3).
Use (4) with the largest such $Y$. Thus the number of different
$d\le X$ visible up to this $T$ is

$$
c\sqrt X\sum_{u\le T}\lambda(u)/u+
O_\epsilon\left(X^{4/9+\epsilon} T^{20/9}\right).
$$

The summed error of (3) costs only $O_\epsilon(X^{4/9+\epsilon}
T^{17/9})$. The collision error saves a power for $\theta<1/40$.

For clarity, let $\chi$ be a cubic character modulo 7 of order
three. For $p\ne7$, $\rho_p=1+\chi(p)+\overline\chi(p)$.
As $\lambda(p^a)=\rho_p+O(1/p)$ for every $a\ge1$, we have

$$
\sum_{u\ge1}\lambda(u)u^{-s}
=\zeta(s)L(s,\chi)L(s,\overline\chi)G(s)
\qquad (\Re s>1),
$$

where $G$ has an absolutely convergent Dirichlet series in
$\Re s>1/2$. Indeed multiply each local series by the three
inverse factors. The linear coefficient is $O(1/p)$ away
from 7 and the remaining bounded coefficients stop at degree
three. The resulting product is positive at 1. Put
$K=|L(1,\chi)|^2 G(1)>0$. Even directly, the real part of
$L(1,\chi)$ is positive by grouping in blocks of length 7,
since the outer two reciprocals sum to more than either inner
symmetric pair.

Here is an elementary summation argument. The coefficients
$h=\chi*\overline\chi$ have partial sums $O(\sqrt z)$ up to
$z$, by splitting the product at $\sqrt z$ and using the bounded
character sums. To sum $1*h$ up to $z$, first take the variable
of $h$ up to $z^{2/3}$. Replacing the floor by its argument
costs $O(z^{2/3}\log(2z))$ by $|h|\le\tau$. Extending the main
sum to infinity costs $O(z^{2/3})$ by partial summation. For
the rest the other variable is at most $z^{1/3}$ and the
partial sums of $h$ again give $O(z^{2/3})$. The main term is
$z|L(1,\chi)|^2$ by convergence from the right. Convolving
with the coefficients of $G$ gives
$\sum_{u\le z}\lambda(u)=Kz+O(z^{2/3}\log(2z))$.
Partial summation gives $K\log T+O(1)$ for the harmonic sum,
proving the third assertion.

The [exact finite checks](check_seventh.py) test local roots,
twists, Möbius counts and repeated classes. The asymptotics
and the [fixed-class count](SEVENTH.md) are written proofs.

We believe the count of different classes at these height cutoffs
is new. See the [comparison](../../PRIOR-WORK.md#seventh-term-counts).
