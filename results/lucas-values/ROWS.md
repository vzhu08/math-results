# Collisions between rows of Lucas polynomials

**Vincent Zhu** · Research direction · 14 December 2026

GPT-6.3 Astra contributed the arguments, source comparison and checks.

Let $F_n(A,B)$ denote the term $U_n$ of $U_0=0,U_1=1$,
$U_{j+2}=A U_{j+1}-B U_j$. We count absolute values, so take
$A>0$. Throughout the note $n\ge5$ is fixed and

$$
D=n-1,\qquad d=\lfloor D/2\rfloor,\qquad
F_n(A,B)=A^D f_n(B/A^2).
$$

Here $f_n(t)=F_n(1,t)$ has degree $d$, with constant term 1
and simple positive roots

$$
t_i=(4\cos^2(i\pi/n))^{-1},\qquad 1\le i\le d .
$$

Indeed, the recurrence gives degree at most $d$ and each
displayed ratio makes the quotient of the two characteristic
roots a nontrivial $n$th root of unity. See also
[Hajdu and Tijdeman, §5](https://arxiv.org/pdf/2408.04982v1#page=11).

We work first with $1\le A\le U$, $|F_n|\le N$,
$U\ge N^{1/D}$, $U\ge2$. The same notation at an index $m\ge n$
uses $E=m-1$ and $e=\lfloor E/2\rfloor$. The constants below
may depend on the fixed indices and on $\epsilon>0$.

## Quadratics and the reflection factors

We have the identities

$$
4 F_5=(2B-3A^2)^2-5A^4,\qquad
3 F_6=A\big((3B-2A^2)^2-A^4\big).
$$

Thus at the same $A$ and same sign, two equal values come from
the same $B$ or from reflections

$$
B+B'=3A^2\quad(n=5),\qquad B+B'=4A^2/3\quad(n=6).
$$

The second reflection is integral precisely when $3\mid A$.
In the real-root region $B<A^2/4$ neither reflection gives
a second input there.

**Other coincidences.** For either $n=5$ or 6 the number of
ordered pairs of inputs giving the same absolute value, excluding
the identities and same-sign reflections just described, is

$$
O_\epsilon(U^{2+\epsilon}).
\tag{1}
$$

Indeed fix $A,R\le U$ and a sign $\sigma=\pm1$ for
$F_n(A,B)=\sigma F_n(R,S)$. In the two cases the equations become

$$
x^2-\sigma y^2=5(A^4-\sigma R^4),\qquad
A x^2-\sigma R y^2=A^5-\sigma R^5
$$

respectively, where $x,y$ are the linear expressions in the
displayed identities. Unless $\sigma=1,A=R$, these have
nonzero right sides. All quantities are polynomially bounded
in $U$ since $N\le U^D$.

For completeness, $a x^2-b y^2=c$ in such a box, with $abc\ne0$,
has $O_\epsilon(U^\epsilon)$ solutions uniformly when the
polynomial height exponent is fixed. If $ab$ is square, factor
$(ax)^2-ab y^2=ac$ and use the divisor bound. Otherwise use the
algebraic integer $ax+y\sqrt{ab}$ of norm $ac$. In the full
quadratic ring of integers, at most $\tau(|ac|)$ integral ideals
have norm $|ac|$, by unique ideal factorization and the three
splitting types. Two generators of the same ideal and same norm
differ by a norm-one unit. In an imaginary quadratic field there
are at most six units. In a real one, units of norm one of
absolute value greater than 1 have absolute value at least
$(3+\sqrt5)/2$ in that embedding, by the integral trace. The
absolute values of the generators lie between reciprocal
polynomial and polynomial bounds, using the other embedding
and the nonzero norm. Thus there are $O(\log U)$ choices up to
sign per ideal. This proves (1).

In particular a single real box suffices for the fifth-term
lower bound. For $1\le A\le T$, $1\le -B\le T^2$, all $T^3$
values with multiplicity lie in $[1,5T^4]$ and only
$O_\epsilon(T^{2+\epsilon})$ are lost on removing repetitions.
A [formal check](FifthBox.lean) gives a quantitative version
from the difference of squares.

## Rows of degree at least three

**Proposition.** For $m\ge n\ge7$ the number of coincidences

$$
|F_n(A,B)|=|F_m(R,S)|\le N,\qquad 1\le A,R\le U
$$

excluding identical inputs at the same index, is
$O_\epsilon(U^{2+2/d+\epsilon})$.

**The exceptional ratios.** Fix $A,R$ and a sign $\sigma$.
In scaled coordinates $X=B/A^2,Y=S/R^2$ the equation is

$$
f_n(X)=\lambda f_m(Y),\qquad \lambda=\sigma R^E/A^D .
$$

It is smooth in the affine plane unless $\lambda$ is a ratio of
two critical values. This is a fixed finite set because neither
polynomial has a repeated root.

Here smoothness in the affine plane suffices for absolute
irreducibility. Otherwise write the polynomial over $\mathbb C$
as a product of two factors monic in $X$ after constant scaling.
Both have positive degree in $X$ since the leading coefficient
is constant. Repeated factors are impossible by smoothness.
Their resultant in $X$ is a polynomial in $Y$ with no zero,
since a common point would be singular. But as $Y$ tends to
positive infinity the $d$ roots in $X$, divided by $Y^{e/d}$,
tend in some order to the distinct roots of a nonzero binomial
of degree $d$, by scaling the equation. Every pairwise difference
therefore grows in modulus. The resultant is a product of such
differences, a contradiction.

**A bound on the boxes.** For either row, say the one with $A$,

$$
|B|\ll A^2+(N/A^{D-2d})^{1/d}
\ll U^2 (U/A)^{1/d}.
\tag{2}
$$

The first inequality follows from growth of the polynomial for
large argument. For $R,S$ the same bound holds with $R$ in place
of $A$ and with exponent $1/e\le1/d$, since $N\le U^E$ too.
On the absolutely irreducible curves use
[Pila's bound](https://people.maths.ox.ac.uk/pila/alcurves.pdf#page=1)
in the original integral variables $B,S$. For degree $e$ and
a square of side $L\ge2$ this gives $O_\epsilon(L^{1/e+\epsilon})$
points, independently of the coefficients. Thus at each such
$A,R$ we have at most

$$
O_\epsilon\left(U^{2/d+\epsilon}
\left((U/A)^{1/d^2}+(U/R)^{1/d^2}\right)\right)
$$

points. Sum to obtain the proposed bound, using the full range
of $A,R$ even if one of the rows was originally cut off earlier.

**Reducible curves.** For each exceptional ratio there are only
$O(U)$ pairs $A,R$. Each absolutely irreducible component of
degree at least two contributes
$O_\epsilon(U^{1+1/(2d)+\epsilon})$ per pair by (2) and Pila.
It remains to check lines.

A line component requires $d=e$ by substitution. At the same
index an affine map carrying the root set of $f_n$ onto itself
is real and either the identity or reverses the order with
slope $-1$. Reversal is impossible. The consecutive gaps increase
strictly by strict convexity of $\sec^2 x$ on $(0,\pi/2)$, and
there are at least two gaps. The identity forces $\lambda=1$,
$A=R$ and $B=S$, which was excluded.

At unequal indices, $d=e$ implies $m=n+1$ and $\gcd(D,E)=1$.
For any one fixed exceptional ratio, the positive integer pairs
have the form $A=A_0 t^E$, $R=R_0 t^D$, with one fixed solution
$A_0,R_0$ and positive rational $t$ by coprimality of the
exponents. The denominator of $t$ is bounded in terms of $A_0$.
Thus there are only $O(U^{1/E})$ pairs. Even counting
$O(U^{2+1/d})$ points on each line suffices. This completes
the proposition.

The estimates are for the sum over the indicated boxes, with
no coprimality restriction. They do not depend on an upper
estimate for terms with $A>U$.
