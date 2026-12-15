# Logarithmic powers in two restricted-run tableau series

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#restricted-tableau-runs) · [Study index](../../VERIFY.md#december-15-studies)

**Proposed proofs of Conjectures 1a and 1b.** The argument below and in [Part II](RESOLVENT.md) and [Part III](CORNER.md) is a written proof proposal. Both final nonrecurrence conclusions still require independent mathematical scrutiny. Lean checks the counting reductions and specific analytic components. The argument that connects them remains outside Lean.

[What Lean establishes](#verification) · [Reflection checks](WALLS.md) · [Second corner calculation](SHIFTS.md)

**Claim.** In a standard Young tableau of shape $(n,n,n)$ call a
maximal interval of consecutive integers in one row a run. Let $G(n)$
count the tableaux with every run of length at least two, and $H(n)$
those with every run of odd length. Neither sequence satisfies a
nontrivial homogeneous linear recurrence with polynomial coefficients,
even eventually. These are [Conjectures 1a and 1b of Kauers and
Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/cyt.pdf#page=7).

The leading exponent in both cases is compatible with a recurrence.
We look deeper into the expansion of the generating function. We
construct waves respecting the two walls separately. The residual
from combining them is localized near the corner. Repeated interaction
with that corner produces arbitrarily high powers of a logarithm.

This file constructs the waves. [Part II](RESOLVENT.md) proves the
expansion and reduces both conclusions to two nonvanishing tests.
[Part III](CORNER.md) proves the tests by energy estimates and exact
algebra. Only the last part uses a finite computer calculation.

## 1. A scalar operator on the quadrant

Write the row of each successive integer as a letter. Standardness
is equivalent to the three counts in every prefix being weakly
decreasing. Indeed the first $k$ occurrences of any row fill its first
$k$ columns in order, and the prefix inequalities are exactly what
makes the columns increasing. Use consecutive differences of counts
as coordinates $X=(i,j)$ in $Q=\mathbb N_0^2$. Letters take steps
$$
d_1=(1,0),\qquad d_2=(-1,1),\qquad d_3=(0,-1).
$$
Equal final counts mean return to $o=(0,0)$. On $\ell^2(Q)$ let
$S_b u(X)=u(X+d_b)$ with zero extension. Put
$$
r=f/(1+f)=N/D,\qquad L(t)=I-\sum_{b=1}^3r(t S_b).
$$
The data, with $t_*$ the positive point $f(t_*)=1/2$, are

| sequence | $f(z)$ | $N(z)$ | $D(z)$ | $t_*$ |
| --- | --- | --- | --- | --- |
| $G$ | $z^2/(1-z)$ | $z^2$ | $1-z+z^2$ | $1/2$ |
| $H$ | $z/(1-z^2)$ | $z$ | $1+z-z^2$ | $\sqrt2-1$ |

For either sequence $a$ including $a(0)=1$,
$$
\sum_{n\ge0}a(n)t^{3n}=(L(t)^{-1})_{oo}.\tag{1}
$$
Formally expand the inverse. A maximal block of successive factors in
one direction has series $r+r^2+\cdots=f$. This imposes exactly the
given lengths. Each run is straight, so its endpoints suffice to test
that it stays in $Q$. This also shows $S_b^k$ is the compression of
the full translation by $kd_b$.

Take angles $\theta_1+\theta_2+\theta_3=0$ modulo $2\pi$ and write
$\lambda(t,\theta)=1-\sum_b r(t e^{i\theta_b})$. Thus $L$ is the
compression of the full lattice multiplier $\lambda$ in the plane-wave
convention $\exp(\mathrm i(i\theta_1-j\theta_3))$ with $\mathrm i=\sqrt{-1}$. Both denominators have roots outside
$|z|\le t_*$. For $0\le t<t_*$,
$\Re r(te^{i\theta})\le r(t)$ since $|f(te^{i\theta})|\le f(t)<1/2$
and the maximum real part of $w/(1+w)$ on $|w|\le a<1$ is $a/(1+a)$.
In particular $L$ and its adjoint are bounded below by
$\delta=1-3r(t)>0$ in real part. Hence $L$ is invertible there and
(1) holds by continuation. The scalar unrestricted word series
$1/(1-3r(t))$ bounds convergence.

Let $J u(i,j)=u(j,i)$. Then $L^T=J L J$. Write $L_*=L(t_*)$.
For $q=\cos\theta$, direct substitution gives
$$
\frac{1/3-\Re r(t_*e^{i\theta})}{1-q}
=\begin{cases}
(q+11/4)/(6(q^2-5q/4+13/16))&G,\\
(q+3/2)/(3(-q^2+q+9/4))&H .
\end{cases}
$$
On $[-1,1]$ these are at least $2/21$ and $1/6$, respectively, by
clearing denominators. Thus, writing $\nabla_b$ for the full-lattice
first difference along $d_b$ on zero extensions,
$$
\Re\langle u,L_*u\rangle\ \ge\ C^{-1}\sum_b\|\nabla_b u\|_2^2,
\qquad C=21\ (G),\quad C=12\ (H).\tag{2}
$$
By continuity, $\Re\lambda\ge\delta+c\sum_b(1-\cos\theta_b)$ near
$t_*$ for some $c>0$. The quotient with $r(t)$ in place of $1/3$
has a continuous extension at $\theta=0$. Use $\delta$ as a parameter
near zero, with $t=t(\delta)$ analytic since $r'(t_*)>0$.

## 2. Reflection at one wall

Take $x,y,z$ near 1 with $xyz=1$. The untruncated wave $x^i z^{-j}$
has multipliers $x,y,z$. For a pair $(u,v)$ among these let
$p=uv,\ e=r(tu)+r(tv)$. Define $a,b$ as the inner and outer roots
of $w^2-\ell w+p=0$, where
$$
\ell=\begin{cases}
(e+pt^2(e-1))/(t(e-1))-u-v&G,\\
(1-e)(pt^2-1)/(et)-u-v&H .
\end{cases}
$$
Thus $ab=p$ and $r(ta)+r(tb)=e$. Indeed clearing denominators at
fixed product gives a quadratic for the sum, with roots $u+v,\ell$.
At $t=t_*, u=v=1$, the values of $b$ are $(-11-\sqrt{105})/4$
and $(-3-\sqrt5)/2$. In both cases $a=1/b$, $|a|<1<|b|$.
These are analytic branches and none of $ta,tb$ is a pole locally.

Let $d(u)=u/D(tu)$ and put
$$
F(u,v)=d(u)(u-b),\qquad
C(u,v)=d(u)d(v)(v-u)/d(b).
$$
Here $b=b(u,v)$ is symmetric. Decompose
$r(\zeta)=\sum_\rho c_\rho\zeta/(\rho-\zeta)$ over the two roots of
$D$, with $c_\rho=-N(\rho)/(\rho D'(\rho))$.
For $h_\rho(u)=tu/(\rho-tu)$ we have
$$
F(u,v)h_\rho(v)-F(v,u)h_\rho(u)+C(u,v)h_\rho(b)=0.\tag{3}
$$
In fact $h_\rho(u)/d(u)$ is affine in $u$. This identity cancels
the effect of deleting steps through one wall.

## 3. Combining the reflections

For $u_1,u_2,u_3$ near 1 of product 1, sum the next three rows over
permutations $(l,m,n)$ of $(1,2,3)$, with $(x,y,z)=(u_l,u_m,u_n)$.
Multiply each row by the permutation sign divided by $F(1,1)^3$.
Evaluate the normalization at the same $t$ as the wave.
The resulting sum is $\Phi(i,j)$.

| include | amplitude | wave |
| --- | --- | --- |
| always | $F(x,y)F(x,z)F(y,z)$ | $x^i z^{-j}$ |
| $l<m$ | $C(x,y)F(x,z)F(y,z)$ | $a(x,y)^i z^{-j}$ |
| $m<n$ | $F(x,y)F(x,z)C(y,z)$ | $x^i b(y,z)^{-j}$ |

The last two rows are each half a full signed sum, by antisymmetry
of $C$. Thus $\Phi$ alternates in the three inputs. For
$u_l=e^{\mathrm i\theta_l}$, let $E=(L-\lambda)\Phi$. Compute $E$ from **only**
the last two rows, retaining the same signed amplitudes and replacing
their waves respectively by
$$
\sum_\rho c_\rho h_\rho(z)a(x,y)^i(t/\rho)^j,\qquad
\sum_\rho c_\rho h_\rho(a(y,z))
        (t/(\rho b(y,z)))^i b(y,z)^{-j}.\tag{4}
$$
In particular $E$ decays exponentially in $i+j$, uniformly even in
a complex neighborhood, and is alternating.

To verify this, for any row with multipliers $(X,Y,Z)$ the difference
between the truncated and bulk operators comes from directions 2 and
3. For each pole their corrections to the result of applying $L$ are
$$
c_\rho h_\rho(Y)(t/\rho)^i Z^{-i-j},\qquad
c_\rho h_\rho(Z)X^i(t/\rho)^j.
$$
These follow by finite geometric summation. They hold also for large
$Y$ or $Z$ since the truncation is finite in precisely those directions.
Direction 1 always has $|tX|$ inside the disk of convergence.
Every row has the same bulk eigenvalue. At the first wall pair the
ordinary waves indexed by $(x,y,z),(y,x,z)$ with the second row.
Their first corrections cancel by (3). At the second wall use
$(x,y,z),(x,z,y)$ and the third row. The two corrections left over
are exactly (4).

Continue to [the inverse and logarithmic expansion](RESOLVENT.md).

## Verification

Two preliminary AI reviews examined the reflection and inversion arguments. They are not peer review. The two-wall remainder and the estimates for the weighted inverse in Part II are especially important to check.

The [Lean entry point](lean/Check.lean) contains the formal logarithmic obstruction from the initial study and additional lemmas checked on December 15. See [the replay instructions](../../VERIFY.md#december-15-proof-projects).

* For $G$, the [run-excursion equivalence](lean/AstraLive/YoungRuns1a/RunExcursions.lean) and [Euler implication](lean/AstraLive/YoungRuns1a/TableauEquation.lean) concern the actual count. A recurrence would force a nonzero formal Euler equation.
* For $H$, the [reduction](lean/AstraLive/KauersZeilberger1bReduction.lean) has an explicit `NoBallotEuler` hypothesis. The [analytic implication](lean/AstraLive/KauersZeilberger1bAnalytic.lean) holds initially on $|z|<1/3$.
* For both series, [the formal obstruction](lean/AstraLive/Solution.lean) assumes [expansion data](lean/AstraLive/LogSeries.lean) with symmetry, coupling and nonvanishing. It gives exact growth of the logarithmic degrees and rules out a nonzero Euler equation for those data. The formal proof does **not** construct this expansion for the two tableau series.

The missing steps include identifying the walk series with the inverse operator, proving the wave and weighted estimates, identifying the computed radical expressions with the true corner pairings, and passing from the analytic equation at the critical point to its log coefficients.

Use Python 3.12, SymPy 1.14.0 and python-flint 0.8.0 with assertions enabled. From this directory run

~~~sh
python -B corner.py
python -B shifts.py
python -B walls.py path/to/data
~~~

The [exact calculation](corner.py) and [ball arithmetic](shifts.py) give the same six intervals. [Part I checks](WALLS.md) give the data sources and filenames for [the last command](walls.py). It checks both wall identities and all 200 terms for each count.
