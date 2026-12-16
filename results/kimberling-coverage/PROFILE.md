# Coverage from the distribution of visited positions

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Earlier bound](README.md) · [Prior work](../../PRIOR-WORK.md#position-profiles) · [Finite test](profile.cpp)

Two separate AI sessions reviewed the main conditional argument. The second also checked the two-scale corollary.

AI developed the argument. This is a sufficient condition for
[Kimberling 13(1)](https://faculty.evansville.edu/ck6/integer/unsolved.html),
with the start and positive targets of [A131388](https://oeis.org/A131388).
It is open here whether the condition holds.

## Statement

Start at 1. Never reuse a position or a signed difference. Take the
shortest legal fall, otherwise the shortest legal rise. A rise is
always possible when needed, and the walk cannot decrease forever.

A block consists of one rise and all falls before the next rise.
Block $i$ starts at $x_i$ with rise length $d_i$. Count the sources
of all moves in the first $n$ blocks, including the rise sources.
Put mass $1/n$ at each such position divided by $n$, obtaining a
measure $P_n$. Its total mass is the number of moves divided by $n$.

**Theorem.** If $P_n$ converges weakly, every positive integer is
visited. In fact it suffices that for some $n_j\to\infty$ and a
single measure $P$,

$$
 P_{\lfloor t n_j\rfloor}\ \longrightarrow\ P
 \quad\text{for every rational }0<t\le1.
$$

There is no hypothesis on the order of the rise sources or on the
distribution of the lengths. For example, convergence of the number
of falls divided by the number of rises and convergence of the position
distribution scaled by the number of moves would suffice together.

## Limiting counts

Write $F_n$ for the number of falls through block $n$ and
$B_n=\sum_{i\le n}d_i$. We have
$F_n(F_n+1)/2\le B_n$ by distinctness of fall lengths.
A rise after $k$ moves ends at most at $2k+2$. Each smaller
positive position is either visited or blocked by a used signed
difference. Thus $x_i+d_i\le2(i+F_{i-1})$. Also $d_i\le2i+F_{i-1}-1$
by counting previously visited positions above $x_i$ and used
positive differences. Induction gives $F_i\le2i$ since
$\sum_{j\le i}(4j-3)<(2i+1)(2i+2)/2$. All positions in block $i$
are at most $6i$.

Suppose a fixed positive $s$ is missed. For every $x_i>s$, an earlier
fall of length $x_i-s$ was required. These assignments are injective.
Writing $E_n=(F_n-n)_+$ we get

$$
 \sum_{i\le n} x_i + E_n(E_n+1)/2\le B_n+ns,\qquad F_n\ge n-O_s(1).
 \tag{1}
$$

Take $N=n_j$. Scale time, positions and lengths by $N$, with mass
$1/N$ per observation. Pass to weak limits for the triples
$(i,x_i,d_i)/N$ and for all pairs $(i,z)/N$ with $z$ a move source
in block $i$. Denote the limits by $\mu$ and $\sigma$ respectively.
The time marginal of $\mu$ is Lebesgue measure on $[0,1]$.
The position marginal of $\sigma$ and the length marginal of $\mu$
are dominated by Lebesgue measure. These claims follow from distinctness.

The hypothesis gives the cumulative position measure through time $t$
as $t$ times the pushforward of $P$ under $z\mapsto tz$, first by
squeezing between nearby rational cutoffs and then for every $t$.
In particular the time marginal has constant density, so there are
no time atoms, including at the endpoints. Consequently

$$
 \sigma(dt,dz)=dt\int \delta_{tv}(dz)\,\nu(dv) . \tag{2}
$$

Indeed, in coordinates $(t,v=z/t)$ the measure of any time interval
$(0,t]$ with $v$ in a given set is proportional to $t$, by scaling
the whole history on $(0,t]$. That scaling law follows by applying
the cumulative formula to every earlier cutoff. Denote the conditional
law of $(x/t,d/t)$ in $\mu$ by $\mu_t$. Its first marginal is dominated
by $\nu$ almost everywhere. Its mean first coordinate is $m(t)$.
There is no mass at position zero. By (2), the historical position
density through time $t$ at $z>0$ is $p(z/t)$, where

$$
 p(a)=\int_{v\ge a}\frac{\nu(dv)}v,\qquad
 \int\frac{\nu(dv)}v\le1 . \tag{3}
$$

The bound follows from the marginal domination and monotonicity.

## How fast can the largest lengths grow?

Let $L(t)$ be the essential supremum of the scaled length $d$
under $\mu$ through time $t$, with $L(0)=0$. Then $t\le L(t)\le4t$.
For every support point $(t,x,d)$ with $t>0$ and interval $J\subset(0,d)$,

$$
 \int_J (1-p((x+u)/t))\,du \ \le\
 \mu\{(r,x',d'):r<t,\ d'\in J\}. \tag{4}
$$

Indeed each smaller length was used earlier or would land at an
earlier position. Approximate the support point by actual rises.
The marginal bounds and absence of time atoms allow passage to
the limit including the moving endpoints. Counting all positions
of a boundary block instead of just its earlier ones costs vanishing
mass. Endpoint choices in an interval do not affect the estimates.

Put $v_0=\inf\operatorname{supp}\nu$. Every support point as above
has $x/t\ge v_0$. On $a\le r\le1$ with $a>0$, to estimate
$L(r)-L(a)$ take points with $a<t\le r$ and $d>L(a)$.
In (4) use $J=(L(a),d)$. The integrand is at least
$1-p(v_0+a)>0$ by (3), and the right side is at most $r-a$.
Taking the supremum proves local Lipschitz continuity away from zero.
The continuous monotone function $L$ is absolutely continuous also
on $[0,1]$ by integrating from $a$ and letting $a\downarrow0$.
Using rational cutoffs now gives $d\le L(r)$ almost everywhere,
hence on the full support by closedness.

We claim that

$$
 L'(t)\le m(t)\quad\text{almost everywhere}. \tag{5}
$$

Write $\alpha(t)$ for the conditional mass on $d=L(t)$ at time $t$.
Take an interior differentiability point with $L'(t)>0$ that is a
Lebesgue point for this density and the densities of
$0<L(r)-d<1/k$ for each positive integer $k$. Require also the
conditional support and domination properties above. These conditions
cost a null set. The near-graph densities tend to zero at such a point.

For any support point with $d=L(t)$ take $J=(L(t-h),L(t))$
in (4). Only times in $(t-h,t)$ can contribute. For any fixed $k$,
all contributing lengths for sufficiently small $h$ lie on the
graph or in the indicated strip. Divide by $h$, let $h\downarrow0$
and then $k\to\infty$. By left continuity of $p$,

$$
 L'(t)(1-p(x/t+L(t)/t))\le\alpha(t). \tag{6}
$$

There is at least one such support point by continuity and the
increase from $t-h$. Hence $\alpha(t)>0$.

Choose the largest $x/t$ in the support of the conditional record
part, and write $b=x/t+L(t)/t$. Let $\lambda$ be the first marginal
of $\mu_t$, and $q=\lambda([0,b))\ge\alpha(t)>0$. By (3) and (6),

$$
 L'(t)\int_{v<b}\frac{\lambda(dv)}v \le \alpha(t)\le q .
$$

Thus $L'(t)$ is at most the harmonic mean of $v$ in this group,
hence at most its arithmetic mean. Every excluded value is larger.
This proves (5).

## Zooming in at zero

Pass (1) to each prefix in the limit. Dropping the nonnegative
excess term gives

$$
 \int_0^t r L'(r)\,dr\le\int_0^t r m(r)\,dr
 \le\int_{r\le t} d\,d\mu\le\int_0^t L(r)\,dr .
$$

Consequently $D(t)=t^{-2}\int_0^t L(r)\,dr$ is nonincreasing by
integration by parts. It is bounded between $1/2$ and $2$, so let
$c=2D(0+)$. For any $h\downarrow0$, $L(ht)/h$ converges to
$ct$ for $0<t<1$. Indeed its integral up to $t$ converges to
$ct^2/2$, and these functions are nondecreasing. The convergence
also holds in integral by domination. For each $0<t<1$ the total
slack in the preceding inequalities at $ht$, divided by $h^2$,
tends to zero since it equals $2t^2 D(ht)-tL(ht)/h$.

Restrict both limiting measures to times up to $h$, divide all
coordinates and masses by $h$ and take a further weak limit.
This is itself a limit of walks as above, by first taking $N$
large at each fixed $h$ and then choosing a diagonal subsequence
of cutoffs $M=\lfloor hN\rfloor$. In detail, for fixed $h$ the time
boundary has no mass and $M/N\to h$, so the measures at cutoff $M$
converge to both rescaled restrictions. Along a convergent blowup
subsequence $h_k\downarrow0$ choose $N$ large enough that $M\ge k$
and each approximation is within $1/k$ in a metric for weak
convergence. Formula (2) stays the same. The rescaled length lies
below $L(hr)/h$ at time $r$. Through any fixed $t<1$ the integral
of this gap tends to zero by the slack estimate. As $L(hr)/h$
converges in integral to $cr$, the triangle inequality forces
$d=cr$ at time $r$ almost everywhere in the new limit. The new length supremum is exactly $ct$.
By (1) and (5), now applied to this limit, $m(t)=c$ almost everywhere,
and $F_n/n$ tends to 1 on these cutoffs. Indeed the excess term in
(1) must vanish after division by $n^2$, while the fall count is
at least $n-O_s(1)$.

Equality in the harmonic-mean argument forces $x=ct$ almost
everywhere as well. In fact all rises are on the length graph,
so $q=1$ and the harmonic and arithmetic means coincide.

## The unused length

In this last limit the rises start at $ct$ and end at $2ct$.
There are asymptotically no consecutive rises in proportion. A rise
followed by a rise would have its target equal to the next source,
incompatible with the two limits outside an initial interval of
arbitrarily small size. Since $F_n/n\to1$, all but a vanishing
proportion of fall sources are therefore rise targets. The position
density through time one is $3/(2c)$ on $(0,c)$ and $1/(2c)$ on
$(c,2c)$. Thus $c\ge3/2$.

The length density is $1/c$ on $(0,c)$. There are consequently
unused integer rise lengths through the cutoff whose scaled values
lie in $(c/4,c/2)$. Choose one for each cutoff and pass to a limit
$q\in[c/4,c/2]$. For all but a vanishing fraction of the last tenth
of the rises, this length is shorter than the actual rise. Their
sources translated by the chosen length must be distinct already
visited positions. In the limit this puts mass at least $1/10$ in
$[0.9c+q,c+q]$. But this interval is inside $(c,2c)$ and its mass
is $1/20$. One can first enlarge both ends by any positive tolerance
and then let it decrease, using the absence of atoms.

The contradiction proves the theorem.

## A test at two scales

Write $D_b(n)$ for the sup norm distance between cumulative
distribution functions of $P_n$ and $P_{\lfloor n/b\rfloor}$
without normalizing their masses. It suffices that

$$
 \liminf_{N\to\infty}\frac1N\sum_{n=3}^N(D_2(n)+D_3(n))=0.
$$

Indeed, along a sequence of such $N$ extract a limit of the joint
time-position measures as before, now without assuming convergence
at earlier cutoffs. The time marginal is atomless. In any $k$ blocks
through $N$, the total descent is at most $6Nk$, so by distinctness
there are at most $\sqrt{12Nk}$ falls there. The position marginal
still has density at most one.

For each $0<t\le1$, the measures $P_{\lfloor tN\rfloor}$ converge to
a measure $Q(t)$ by restricting to time $t$ and rescaling coordinates
and mass. The same limit holds if the cutoff differs by a bounded
integer. The function $Q$ is weakly continuous for $t>0$ by the same
restriction argument. All its measures are atomless. Thus cumulative
distribution functions converge uniformly at each fixed $t$, by a
finite partition into intervals of small limiting mass.

Integrate the two distances with $n=\lfloor tN\rfloor$ over $0<t<1$,
setting them to zero for $n<3$. The hypothesis and bounded convergence
force $Q(t)=Q(t/2)=Q(t/3)$ almost everywhere, hence everywhere by
continuity. In logarithmic time the function on the half-line has
periods $\log 2$ and $\log 3$. Extend periodically by the first
period. The second remains a period, and irrationality of their ratio
forces constancy. This gives the hypothesis of the theorem.

## Finite comparisons

Run the following in this directory on Linux.

```sh
g++ -std=c++17 -O3 -Wall -Wextra profile.cpp -o /tmp/profile-check
/tmp/profile-check 23
```

Three copies of the walk stop just before the next rise at the three
cutoffs. Their bitsets give all move sources after excluding the final
unused source. The comparison scans the entire common grid, since all
jumps of all three cumulative distribution functions are on this grid
when $n$ is a multiple of six.

| Rises $n$ | Moves | Sum of rises | $nD_2(n)$ | $nD_3(n)$ |
| ---: | ---: | ---: | ---: | ---: |
| 1572864 | 3145726 | 1256180260337 | 37743 | 270819 |
| 3145728 | 6291454 | 5028395074696 | 54152 | 530204 |
| 6291456 | 12582910 | 20017641010890 | 341090 | 942669 |
| 12582912 | 25165822 | 79669716828589 | 789261 | 1638886 |
| 25165824 | 50331646 | 318793784062798 | 1117000 | 2308268 |

These samples fluctuate. They do not evaluate the required average,
and I have no bound forcing it to zero. The proof of the implications
is written mathematics without Lean verification.
