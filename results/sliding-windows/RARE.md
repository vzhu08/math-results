# The limiting gap for a rare block

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the argument and supporting checks.
See the [main note](README.md) for the assumptions and scope.
We believe the [ordered-limit optimum over all rare blocks](../../PRIOR-WORK.md#rare-block-optimum)
is new.

This note answers a restricted version of
[Xiang and Zhang's question after Theorem 1.5](https://arxiv.org/pdf/2609.27836v3#page=7).
Their §9 constructs nested examples with upper bound $q_{m-2}$
on the optimal normalized gap. We find the exact infimum for
*all* killed blocks in the ordered rare-root limit, also at
fixed limiting base gap. The unrestricted finite-window constant
is a separate question.

## Model and result

Put $m=d+1$. On the $d$ rare states take a substochastic $Q$
of spectral radius $\rho<1$ reversible for positive weights $\nu$.
Let $\kappa=\mathbf1-Q\mathbf1$. Use $P_\eta(i,0)=\kappa_i$,
$P_\eta(i,j)=Q_{ij}$ on rare rows and
$P_\eta(0,i)=\eta\nu_i\kappa_i$ for $i>0$, completing row zero
by a self-loop. For small $\eta>0$ this is irreducible and
reversible with weights $(1,\eta\nu)$. Its right spectral gap
converges to $\gamma=1-\rho$ by continuity, including at
reducible $Q$.

Let $\widetilde P_{\eta,n}$ be the stationary projected kernel
on length-$n$ count vectors. Its Dirichlet form on a function
$F$ is half the expected squared difference between its values
on adjacent stationary windows. For each $Q$ the limit

$$
\Lambda(Q)=\lim_{n\to\infty}\lim_{\eta\downarrow0}
 n\,\mathrm{Gap}(\widetilde P_{\eta,n})
\tag{1}
$$

exists. When $Q$ has several components the formula below uses
the chosen weights, and the infimum separates over the disjoint
nonzero count supports. For $0<\rho<1$,

$$
\inf_{Q:\,\mathrm{spr}(Q)=\rho}\Lambda(Q)=L_d(\rho)
\tag{2}
$$

with $L_d$ from [STOPPED](STOPPED.md). Consequently the infimum
of (1) divided by the limiting base gap, allowing $\rho$ to vary,
is exactly $q_{m-2}$. The order of limits matters.

## First variation

Use one rare excursion $X_1,\ldots,X_T$, with first letter
drawn proportionally to $\nu_i\kappa_i$, and transition and
killing given by $Q,\kappa$. Its law is invariant under
reversal. Surround it by zeros and let $F_t$ be the value on
the $n$ letters ending at $t$, after setting $F(0)=0$ in the
rare count coordinates and extending by zero off support. Define

$$
M_n=\mathbb E\sum_{t\in\mathbb Z}F_t^2,\qquad
D_n=\tfrac12\mathbb E\sum_{t\in\mathbb Z}(F_t-F_{t-1})^2 .
$$

These are the first-order coefficients of the stationary
variance and energy after removing the common entrance rate
$\eta\sum_i\nu_i\kappa_i$. Indeed, mark the unique excursion
meeting the window or adjacent pair. Each placement and word
has its stationary entrance rate times its excursion probability.
Summing over entrances counts every nonempty observation once
unless two excursions meet it. For fixed $n$, the latter costs
$O_n(\eta^2)$, by stationarity and the $O_n(\eta)$ conditional
chance of a further entrance after return. The squared mean
is also $O_n(\eta^2)$. These expansions are in fixed dimension.

There is a small support issue. A count vector obtainable only
by several excursions has zero first-order mass. For (1) we
must also control tests supported there. We do this below.

## Excursion variational formula

Write $C_t$ for the count of the first $t$ letters of a
single excursion. For finitely supported tests $f$ on rare
counts, $f(0)=0$, set

$$
\lambda(Q)=\inf_f
\frac{\mathbb E\sum_{t=1}^T(f(C_t)-f(C_{t-1}))^2}
{\mathbb E f(C_T)^2}
$$

over positive denominators. We prove $\Lambda(Q)=\lambda(Q)$.
The lower bound $\lambda(Q)\ge L_d(\rho)>0$ follows from
[the stopped inequality](STOPPED.md). For the upper bound on
$\Lambda$ take $F=f$ in the first variation. Then
$M_n/n\to\mathbb E f(C_T)^2$ since all but $O(T)$ placements
either see the whole excursion or see nothing. For $D_n$, a
fixed word eventually contributes only its prefix and suffix
differences. Their expectations are equal by reversal. Since
$T$ has geometric tails and $f$ is bounded, dominated convergence
proves $\limsup_n\limsup_{\eta\downarrow0}n\,\mathrm{Gap}
\le\lambda(Q)$.

## All orders of rarity

For fixed $n$ group nonempty counts $k$ by the fewest rare runs
$r(k)$ meeting a window with that count. Count a cut run too.
Supports are independent of small positive $\eta$. The stationary
mass at $k$ has order $\eta^{r(k)}$ with positive leading
coefficient, by expanding the path probabilities. A window
starting rare pays one factor $\eta$ through its stationary
weight. Each later entrance pays another.

Symmetrize the kernel using square roots of the masses.
Between two layers of different order the entries go to zero,
since edge mass is at most the smaller vertex mass. Within
each layer they have limits by the same finite expansions.
The empty count forms its own limiting block with eigenvalue
1. Thus the inner limiting gap is the smallest over $r\ge1$
of the limiting Rayleigh quotients for functions supported on
layer $r$, extended by zero elsewhere and using second moments
in place of variances. This follows by finite-dimensional
spectral continuity, including if another block has eigenvalue 1.

Here is the path representation for the layer $r$ quotient.
Use $r$ independent complete excursions, inserting arbitrary
positive integer gaps of zeros between them and surrounding
the result by zeros. Sum over all gaps with counting measure
and over all translations of the window. Then $M_{n,r},D_{n,r}$
defined as $M_n,D_n$ with this extra gap sum give the quotient
$D_{n,r}/M_{n,r}$. Indeed, a nonzero value requires all $r$
excursions to meet that window. On a nonzero edge at least one
of its two windows has this property. An extra excursion meeting
their union costs higher order. For fixed gaps and complete words
the stationary weight has the $r$ entrance factors, the excursion
probabilities and the powers of the root holding probability
inside the gaps. After division by
$(\eta\sum_i\nu_i\kappa_i)^r$ the remaining scalar tends to 1.
One may extend cut runs outside the observed segment and sum
over the extensions. This counts each marked configuration once.
The internal gaps in contributing configurations are bounded by
$n+1$, and the placement count is bounded by a constant depending
on $n,r$ times $1+\sum_i T_i$. This gives domination.

## Boundary control uniform over the layers

Fix the gaps and all but the last excursion. Let $B_0$ be the
length from the first rare letter up to, but excluding, the
start of the last run, with $B_0=0$ for one run. Set $l=n-B_0$.
Let $Y_t$ be the value on the window ending at letter $t$ of
the last run, so $Y_0=0$. Using $\int$ for the gap sum and the
expectation over the fixed background, we have

$$
D_{n,r}=\int\mathbb E\sum_{t=1}^T a_t(Y_t-Y_{t-1})^2,\quad
a_t=\begin{cases}1&t\le l,\\1/2&t>l.\end{cases}
\tag{3}
$$

Indeed an edge that adds a rare letter must add from the last
run to contribute. An edge dropping a rare letter must drop
from the first. Addition with no drop and drop with no addition
give equal total weights by reversal. Both occur together when
adding at $t>l$ on a potentially nonzero edge. In this last
case, if the first run was already missed even before the step,
both values are zero. When $r=1$ the two ends of the same
excursion play the two roles.

Fully visible placements have multiplicity $(l+1-T)_+$.
Any other contributing placement cuts the right or left end.
Bounding the two sides separately and reversing gives

$$
M_{n,r}\le
\int\mathbb E\left[(l+1-T)_+Y_T^2+2\sum_{t=1}^T Y_t^2\right].
\tag{4}
$$

Let $C_Q=\sum_{h\ge0}\sqrt{\|Q^h\mathbf1\|_\infty}<\infty$.
The triangular summation bound

$$
\left(\mathbb E\sum_{t\le T}Y_t^2\right)^{1/2}
\le C_Q\left(\mathbb E\sum_{t\le T}(Y_t-Y_{t-1})^2\right)^{1/2}
\tag{5}
$$

follows by grouping the increments by age $h$ and applying
Minkowski. An increment at $t-h$ survives to $t$ with conditional
probability at most $\|Q^h\mathbf1\|_\infty$.

For $l\ge1$ multiply $F$ on the complete background plus an
additional count $k\ne0$ by
$\sqrt{(l+1-|k|)_+/n}$, where $|k|$ is total count. Use zero
at $k=0$. This defines an admissible finitely supported test in
the inequality defining $\lambda(Q)$. On the last run it equals
$w_tY_t$ with $w_t=\sqrt{(l+1-t)_+/n}$. The increment is
$w_t(Y_t-Y_{t-1})+(w_t-w_{t-1})Y_{t-1}$, taking $w_0=w_1$.
Here $w_t^2\le1_{\{t\le l\}}$ and the weight difference has
magnitude at most $n^{-1/2}$. By (3)–(5) and Minkowski,

$$
M_{n,r}\le
\left[\frac{n}{\lambda(Q)}
 (1+\sqrt2 C_Q/\sqrt n)^2+4 C_Q^2\right]D_{n,r}.
$$

This holds also when $l<1$ backgrounds occur since their
fully visible term vanishes. It proves (1) and its variational
formula without fixing a test in the inner limit.

One can replace the square-bracketed expression by
$n/L_d(\rho)+4 C_Q^2$. For the first term of (4) use
$(l+1-T)_+\le n1_{\{T\le l\}}$ and apply the stopped
inequality to $Y$ frozen after step $l$ for each $l\ge1$.
Also $C_Q\ll d/\gamma$. Indeed the mean lifetime from any
state is bounded by the sum of the diagonal entries of
$(I-Q)^{-1}$ by first visits, and this trace is at most $d/\gamma$.
Markov's inequality and the Markov property then give a geometric
bound in blocks of length $\lceil2d/\gamma\rceil$.

## Attaining the infimum

For $0<\rho<1$ choose small $\epsilon>0$. Take downward
probability $1-s$ (killing at state 1), upward probability
$\epsilon$ below $d$, and complete each row by holding. This
birth–death block is reversible, with entrance at 1. Choose
$s=s_\epsilon\to\rho$ so its spectral radius is exactly $\rho$.
This is possible by continuity and convergence to the triangular
block of radius $s$ when $\epsilon=0$.

Let the $v_i$ and $z$ be as in the sharpness construction of
[STOPPED](STOPPED.md), and use the count test

$$
f(k)=1_{\{k_d>0\}} z^{k_d-1}\prod_{i<d}(1+v_i)^{k_i},
$$

first cut off at total count $N$. In the defining ratio of
$\lambda(Q)$ divide numerator and denominator by $\epsilon^{d-1}$
and let $\epsilon\downarrow0$. Only finitely many letters up to
$N+1$ matter. Reaching $d$ requires at least $d-1$ upward
steps. At that order the ascent is monotone with holds, and
afterwards only holds and downward moves are possible.

Now send $N\to\infty$. On an ascent with $a_i\ge1$ visits to
$i<d$, the remaining weight is $\prod_{i<d}\rho^{a_i-1}$.
The ascent multiplies all the values starting with the first
visit to $d$ by $\prod_{i<d}(1+v_i)^{a_i}$. The squared
multiplier is summable against those weights, since
$\rho(1+v_i)^2<1$ for $i<d$. The descent starting at $d$ is
precisely the sharpness process. Its total expected sum of
squared values is finite because also $\rho z^2<1$. These
bounds justify removing the cutoff, including its last edge.
The ascent factors cancel. Taking $z\uparrow1/\sqrt\rho$
proves (2), with the empty ascent allowed when $d=1$.

The unrestricted order of limits, in which both the base kernel
and window length can vary together, is not treated by (1).
