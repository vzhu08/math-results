# A comparison for a fresh entrance near a sign

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Prior work](../../PRIOR-WORK.md#fresh-entrances) · [Random signs](README.md) · A separate AI session reviewed this written argument.

An AI lead developed this argument for [Althöfer's Prize 0](https://althofer.de/collatz-prizes.html).
It transfers the [rational comparison](CHARGING.md) to integer
trajectories without a hypothesis on their residues modulo powers of
three. The estimate is weighted and does not prove absorption.

## Statement

Start at any positive odd integer $x$ and iterate
$X_{i+1}=\operatorname{odd}(3X_i\pm1)$ with independent fair signs.
Write $d(y)=\max(v_2(y-1),v_2(y+1))$ for $y>1$. Denote total
halvings in the first $m$ moves by $K_m$, their sum truncated to two
**on each move** by $S_m$, and the excess by $E_m=K_m-S_m$.
Use $\lambda,p_0,I,\theta_0$ as in [the rational note](CHARGING.md)
and set $g=\lambda-3/2$.

Fix $\theta>\theta_0$ and $\epsilon>0$. There are $C,c>0$ depending
only on these two parameters such that for any integers $m\ge1$ and
$D\ge\max(2,(g+\epsilon)m)$, with
$$
 F=\{X_m>1,\ d(X_{m-1})<D\le d(X_m)\},
$$
one has
$$
 \mathbb E_x[2^{-\theta E_m}\,;\ F]
 \le C\big(\Pr_x(E_m\ge D-\epsilon m)+e^{-cm}\big).       \tag{5}
$$
In particular, the chance of such an entrance **with at most $L$
excess halvings** is bounded by the right side times $2^{\theta L}$.
The competing large excess may occur along other sign histories
from the same $x$. There is no pathwise implication.

## Two estimates for the smaller process

Choose $\kappa$ slightly above $\theta_0$ with $\kappa<\theta$.
For the integer iteration started at a nonzero signed odd $q$, let
$\tau$ be the first time the absolute value is one, allowing time zero.
Then for $h\ge0$,
$$
 \mathbb E_q[2^{-\theta E_h}\,;\ \tau=h]\le C\rho^h |q|^{-\kappa}
 \quad\text{for some }\rho<1.                              \tag{6}
$$
Indeed, for $|q|\ge5$ the expected one-step value of $|X_1|^{-\kappa}$
times the weight, divided by $|q|^{-\kappa}$, is at most
$$
 f(\kappa,t)=\tfrac12\left((2/3)^\kappa(1+t)^{-\kappa}
             +(4/3)^\kappa(1-t)^{-\kappa}\right),\qquad
 t=1/(3|q|).
$$
Drop $2^{-(\theta-\kappa)E_1}$ and pair the larger baseline with
the smaller numerator for the upper bound. This expression increases
with $t$. At $\kappa=1/2$ and $t=1/15$ it equals
$(\sqrt{5/8}+\sqrt{10/7})/2<0.994$. Since $0.49<\theta_0<1/2$,
convexity in $\kappa$ gives the required bound with
$\theta_0<\kappa\le1/2$. The possible state $|q|=3$ needs just one
bounded factor at the start, since no subsequent state is divisible
by three. Iterate the estimate, discarding trajectories that stopped
too early, to get (6).

We also need the following version of (1). For some $\beta>0$
and all sufficiently large $l$, every odd reduced $a'/3^l$
with $|a'/3^l|\le2^{\beta l}$ satisfies
$$
 \mathbb E[2^{-\theta E_l}|Y|^{-\kappa}\,;\ Y\ne0]
 \le C Z_l(a').                                          \tag{7}
$$
In the last-excursion proof of (1) take $\beta$ small enough that
$I'(p_0+\beta)<\kappa$. The initial state still lies in the barrier.
Omit the upper cutoff $M$. For a nonzero terminal $Y$ the logarithmic
calculation gives
$$
 j-rp_r=-E_r-\log_2|Y|+O(1),
$$
where $j$ counts the twos in the last $r$ steps and $E_r$ in this
calculation denotes their excess alone. The errors at small remaining
levels are uniform even for large numerators. In the likelihood ratio
the extra factor $|Y|^{I'(p_r)}$ is absorbed by $|Y|^{-\kappa}$.
The midpoint estimate and summation are unchanged. This proves (7).

## A unique rational starting value

Let $0<\eta<\min(\epsilon/4,\beta/8)$. Discard $E_m>\eta m$
at exponentially small cost in the weighted expectation. Also
discard paths with some $|S_j-3j/2|>\eta m$ for $j\le m$.
Their probability is exponentially small by the fair binomial
tail bound and a union bound. Below, $m$ is sufficiently large.
For each remaining trajectory in $F$ choose $\sigma=\pm1$ with
$v_2(X_m-\sigma)\ge D$ and put
$$
 a=3^m x-2^{K_m}(X_m-\sigma)
   =2^{K_m}\sigma-\sum_{i=0}^{m-1}3^{m-1-i}2^{K_i}s_{i+1},
$$
where $s_{i+1}$ is the actual sign. This integer is odd. Since
$K_i\le3i/2+2\eta m$,
$$
 |a|/3^m\le(1+m/3)2^{2\eta m}\le2^{3\eta m}.
$$
All these values agree modulo $2^{\lceil (3/2-\eta)m+D\rceil}$.
This modulus exceeds twice the size bound since
$D\ge(g+\epsilon)m$ and $4\eta<\epsilon$. Thus there is at most
one $a$ for the entire event retained. If none exists we are done.

Reduce $a/3^m=a'/3^l$ with $0\le l\le m$ and put $h=m-l$.
Follow the same signs from $a'/3^l$ for $l$ rational moves and
then $h$ integer moves. On the trajectories retained, all these
halving counts coincide with the actual ones. Indeed, the initial
difference is $2^{K_m}(X_m-\sigma)/3^m$. At step $i$ after division
it becomes $2^{K_m-K_i}(X_m-\sigma)/3^{m-i}$, of valuation at least
$D$. Induction applies since the raw difference at each step is
divisible in the two-adic sense by the full actual power of two
and an additional $2^D$. The terminal shadow is $\sigma$.
If $h>0$, the integer portion first reaches absolute value one on
its last move. Any earlier hit would persist, implying
$d(X_{m-1})\ge D$.

If $h\ge m/2$, (6) gives an exponentially small bound by conditioning
on the first $l$ signs and dropping their weight. If $h<m/2$, then
$l>m/2$ and $|a'/3^l|\le2^{\beta l}$. Apply (6) after the first
$l$ moves, including $h=0$, and then (7). This bounds the retained
weighted mass by $C Z_l(a')$. For both estimates we enlarged the
event after fixing $a$, using ordinary independent signs.

Finally $v_2(3^l x-a')=v_2(3^m x-a)\ge(3/2-\eta)m+D$.
Any zero in the rational process by time $l$ forces at least that
many integer halvings by then, by the common-sign identity.
Except on a set of exponentially small probability we also have
$S_m\le(3/2+\eta)m$. Hence
$$
 Z_l(a')\le\Pr_x(E_m\ge D-2\eta m)+O(e^{-cm}).
$$
This proves (5) upon enlarging constants for bounded $m$.

Equation (5) is uniform in the window start. A path can still
accumulate enough earlier excess to make the weight very small.
A comparison strong enough to sum the *unweighted* lengths of the
resulting phases is missing. No Lean verification is claimed.
