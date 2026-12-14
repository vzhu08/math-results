# The number of integers represented by a Lucas term

**Vincent Zhu** · Research direction · 14 December 2026

GPT-6.3 Astra contributed the argument, literature comparison,
formalization of a fifth-term estimate and finite tests.

In [Hajdu and Tijdeman, Remark 4](https://arxiv.org/pdf/2408.04982v1#page=5)
or [Remark 3 of the 6 January 2025 manuscript](https://dea.lib.unideb.hu/server/api/core/bitstreams/e470e865-75d8-4a19-b6e4-afaba9292a3c/content#page=6),
the authors expect a lower bound of order $N^{3/(n-1)}$ at
every fixed index $n\ge5$. They obtained this for odd $n\ge7$
and a weaker bound at the remaining indices. We give a proposed
proof for every $n\ge5$, using only real characteristic roots
for this conclusion. We also give asymptotics and a range of
lower-order terms.

## Results

Use integer $A,B$ with $AB\ne0$ and characteristic roots of
$x^2-Ax+B$ whose ratio is not a root of unity. Write
$F_0=0,F_1=1,F_{j+2}=A F_{j+1}-B F_j$ and

$$
L_n(N)=\{|F_n(A,B)|:\ |F_n(A,B)|\le N\},\qquad
L_{\ge n}(N)=\bigcup_{m\ge n} L_m(N).
$$

Thus only distinct absolute values are counted. Denote the
real-root restriction by $L_n^{\rm r}$. We can take $A>0$
since changing its sign preserves the absolute value. No
coprimality condition is imposed.

Let $D=n-1$, $d=\lfloor D/2\rfloor$, $Y=N^{1/D}$ and
$f_n(t)=F_n(1,t)$. Define

$$
V_n(J)=\frac13\int_J |f_n(t)|^{-3/D}\,dt,\qquad
V_n=V_n(\mathbb R),\qquad V_n^{\rm r}=V_n((-\infty,1/4)).
$$

These are positive and finite. For every fixed $n\ge5$,

$$
|L_n^{\rm r}(N)|\sim V_n^{\rm r}N^{3/D}.
\tag{1}
$$

In particular **both lower bounds in the remark follow**.

For all characteristic roots, let $c_5=1/2$, $c_6=5/6$ and
$c_n=1$ for $n\ge7$. Write

$$
\theta_4=2/3,\qquad \theta_5=1/2,\qquad
\theta_D=\frac{2+2/d}{D-1+2/d}\quad(D\ge6).
$$

For every fixed $n\ge6$ we have, for every $\epsilon>0$,

$$
|L_n(N)|=c_n V_n N^{3/D}+O_{n,\epsilon}(N^{\theta_D+\epsilon}),
\tag{2}
$$

$$
|L_{\ge n}(N)|=
\sum_{\substack{m\ge n\\ 3/(m-1)>\theta_D}}
 c_m V_m N^{3/(m-1)}
 + O_{n,\epsilon}(N^{\theta_D+\epsilon}).
\tag{3}
$$

Here $\theta_D<3/D$. For example (3) includes a second term
from $n=10$ on. As $n$ grows the number of terms is asymptotic
to $n/2$. At $n=5$ the argument below proves the leading
lower constant $V_5/2$ for the full set, and the matching
asymptotic with $A\le N^{1/3}$. See [the fifth-term tail](TAIL.md)
for a much larger cutoff. The unrestricted upper estimate
for index five is separate from the question in the remark.

## Input counts in a truncated region

Use the [polynomial and collision lemmas](ROWS.md).
The roots of $f_n$ are simple and greater than $1/4$. The
integral is finite since $3/D<1$ and $3d/D>1$. For $J$ equal
to the whole line or the real-root interval, $V_n(J)$ is the
area of

$$
\mathcal R=\{(x,z): x>0,\ z/x^2\in J,\ |F_n(x,z)|\le1\}
$$

by $z=x^2t$. Its vertical length $w(x)$ satisfies

$$
w(x)\ll_n x^{-(D-2d)/d}\quad(0<x\le 1),\qquad
w(x)\ll_n x^{2-D}\quad(x\ge1).
$$

The first estimate is polynomial growth at large $|t|$. The
second follows since $|f_n(t)|\le x^{-D}$ confines $t$ to
intervals of total length $O_n(x^{-D})$ around simple roots
for large $x$. In the real-root region the length vanishes
for all sufficiently large $x$.

Dilate by $Y,Y^2$ in the two coordinates and restrict $A\le U$
where $U\ge Y$. At each integer $A$ the count differs from
$Y^2 w(A/Y)$ by $O_n(1)$. This includes removal of $B=0$ and
degeneracies, since a root of unity $\zeta$ would give
$A^2/B=2+\zeta+\zeta^{-1}$, an integer in $[0,4]$.
The length is semialgebraic and thus piecewise monotone with
a bounded number of pieces. On $x\ge1/Y$ its variation is
$O_n(Y^{(D-2d)/d})$. Comparison with the integral there, and
the bound on the first interval $0<x<1/Y$, give an input count

$$
V_n(J)Y^3+O_n\left(Y^{2+(D-2d)/d}+U+N U^{3-D}\right).
\tag{4}
$$

The last term bounds the area removed at infinity. It is absent
for the real-root region if $U=C_nY$ with $C_n$ sufficiently
large, which also captures every real-root input. In a fixed
residue class of $A$ modulo 3 the main term is divided by three
with the same error by the same sum with spacing $3/Y$.

## From inputs to values

For the real-root box at $U=C_nY$ we lose at most
$O_{n,\epsilon}(Y^{2+\epsilon})$ inputs for $d=2$, and
$O_{n,\epsilon}(Y^{2+2/d+\epsilon})$ for $d\ge3$ by [ROWS](ROWS.md).
The quadratic reflections have no overlap in that region.
This gives (1).

In the unrestricted region take

$$
U=N^{1/3}\ (D=4),\quad U=N^{1/4}\ (D=5),\quad
U=N^{1/(D-1+2/d)}\ (D\ge6).
\tag{5}
$$

Then $N U^{3-D}=N^{\theta_D}$ and all errors in (4) are
$O_n(N^{\theta_D})$. Indeed for $D\ge6$ the exponent of $Y$
in $N^{\theta_D}$ exceeds $2+2/d$, and the two smaller cases
are immediate. Except for the quadratic reflections, the
collision bound gives an error $O_{n,\epsilon}(N^{\theta_D+\epsilon})$.
At $n=5$ each row is paired by reflection, and at $n=6$ precisely
the rows with $3\mid A$ are paired. The reflections preserve
the entire inequality. Fixed points and partners lost to a
degeneracy or zero parameter affect $O_n(U)$ inputs. Thus the
surviving proportion at index six is $2/3+(1/3)/2=5/6$.
This proves (2) within the cutoff (5) and the fifth-term
claim there.

## Large first parameters for $n\ge6$

For $H<A\le 2H$ with $H\ge U$ and large $N$, every admissible
input must have, for one of the roots $\xi$ of $f_n$,

$$
0<|B/A^2-\xi|\ll_n N/H^D.
\tag{6}
$$

This gives $O_n(H+N H^{3-D})$ choices on this interval.
Sum dyadically up to $H_0=N^{\theta_D}$ to obtain
$O_n(N^{\theta_D})$.

Beyond $H_0$ a rational root gives nothing for large $N$,
as the left side is then $\gg_n H^{-2}$ and
$\theta_D>1/(D-2)$. This handles $n=6$ since its roots are
$1/3,1$. For an irrational root and $D\ge6$, write the ratio
in lowest terms $b/h$. By
[Roth's theorem](https://pub.math.leidenuniv.nl/~evertsejh/Roth.pdf#page=3),
$|\xi-b/h|\gg_n h^{-17/8}$, so $h\gg_n(H^D/N)^{8/17}$.
For a fixed such fraction $A$ must be a multiple of
$\prod_{\ell\mid h}\ell^{\lceil v_\ell(h)/2\rceil}$ over primes
$\ell$, an integer at least $\sqrt h$. Thus at most
$O_n(H(N/H^D)^{4/17})$ inputs give that fraction. There are at
most $O_n(1+N H^{4-D})$ fractions in (6), by spacing of rationals
of denominator at most $4H^2$.

Consequently the dyadic tail is bounded by a constant times

$$
(1+NH_0^{4-D}) H_0 (N/H_0^D)^{4/17}.
$$

Both summands decay geometrically on doubling $H_0$. This is
$O_n(H_0)$ since $\theta_D\ge2/D$ and
$1-\theta_D(D-4)\le1/7$. For the latter check
$\theta_6=8/17$ directly, and for $D\ge7$ use $2/D$.
This proves (2). The use of Roth can make constants ineffective.

## The union over later indices

For fixed $m>n\ge7$, compare the two ranges (5), one for each
index. The cutoff for $m$ is no larger. By the mixed-index
proposition in [ROWS](ROWS.md) the intersection of the sets
of values inside the two ranges has size at most
$O_{n,m,\epsilon}(N^{\theta_D+\epsilon})$. The same bound covers
the two tails since $\theta_D$ decreases. At $n=6$ even the
entire term $|L_7(N)|$ is $O(N^{1/2})$.

For clarity about uniformity, [Hajdu and Tijdeman, Theorem 2.1](https://dea.lib.unideb.hu/server/api/core/bitstreams/e470e865-75d8-4a19-b6e4-afaba9292a3c/content#page=3)
gives $|F_m|\ge|\alpha|^{m/2}$ for all sufficiently large
$m$, uniformly, with $|\alpha|$ the larger root modulus.
Indeed $|\alpha|\ge\sqrt2$ and the exponent losses in that
theorem are $O(1+\log^2 m)$. Hence for large fixed $M$ the
indices $m\ge M$ contributing up to $N$ satisfy $m=O(\log N)$
and $|A|\le2N^{2/M}$, $|B|\le N^{4/M}$. Their total contribution
is $O(N^{6/M}\log N)$. Take $6/M<\theta_D$.
For the finitely many other indices use (2) and subtract at
most the sum of the pairwise intersections. This proves (3).

## Why the tail needs care

There are two issues in the upper-bound proof in the
[January manuscript, §5](https://dea.lib.unideb.hu/server/api/core/bitstreams/e470e865-75d8-4a19-b6e4-afaba9292a3c/content#page=13).
In Case 3 the asserted exclusion for large negative $B$ breaks
down at even indices. For example $F_6(1,-b)=(1+b)(1+3b)$,
so $b>17N^{2/5}$ is possible with $N=F_6(1,-b)$ and large $b$.
This corresponds to the integrable singularity at zero in (4).

In Case 4 an interval for $A$ is counted by its length without
rounding. At $n=5$ take $A$ large, $N=2A^2$ and $B$ nearest
to $((3+\sqrt5)/2)A^2$. Then $|F_5|\le N$, the pair is
nondegenerate and $B>17N^{1/2}$. But the asserted bound per
$B$ is $2c_3 N B^{-3/2}=O(1/A)<1$ for a constant depending
only on $n$. These counterexamples concern the two proof steps.
They do not refute a global upper bound. We use the separate
growth theorem for the union and neither of those steps.

We believe the lower order at the previously missing indices,
the asymptotic with its constants and the expansion for the union
are new. See the [dated comparison](../../PRIOR-WORK.md#counting-lucas-values)
and [verification details](README.md#verification).
