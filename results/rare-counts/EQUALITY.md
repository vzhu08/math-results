# Equality and approximate separation in the strong FKG inequality

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Use a partition of the Boolean cube into bottom $D$, top $U$ and
branches $S_i$, with a monotone map to this order. In particular
distinct branches are incomparable. Use independent coordinates
after fixing any deterministic ones. Let $d,u,s_i$ be the masses.
[Gladkov, Theorem 2.1](https://arxiv.org/pdf/2305.02653#page=2)
gives

$$ H=du-\sum_{i<j}s_i s_j\ge0. $$

Here is a classification of equality on finite products and a
quantitative estimate for approximately separated bottom boundaries.

## Equality

Equality with at least two occupied branches requires **exactly two**.
In that case the two increasing events $U\cup S_1$ and $U\cup S_2$
depend on disjoint sets of coordinates, and this condition suffices.
With fewer branches equality is just $du=0$.

The [Lean proof](finite-equality/README.md) checks both directions
of this finite classification after deterministic bits are fixed.
The quantitative estimate and limiting statements remain written.

For the proof, fix a coordinate of bias $p$. In the remaining cube let
$x_i,y_i,z$ be the probabilities that its up-edge goes respectively
from $D$ to $S_i$, from $S_i$ to $U$, or from $D$ to $U$. Writing $H_0,H_1$
for the sections, the quadratic calculation in Gladkov's proof gives

$$
 H=(1-p)H_0+pH_1+p(1-p)
 \left[z^2+z\sum_i(x_i+y_i)+\sum_i x_i y_i+
       \sum_{i<j}(x_i x_j+y_i y_j)\right].
$$

At equality there are no direct jumps. Each coordinate can leave
$D$ for at most one branch. Assign it to that branch whenever it does.
Every minimal point of $D^c$ lies in a branch and uses only bits
assigned to it. Indeed lowering any positive bit goes to $D$.
Here $d>0$ by the assumption of two occupied branches and $H=0$.

Let $A_i$ be the event of containing a minimal point of color $i$.
These events use disjoint blocks, so are independent. They cover
$D^c$, and $S_i$ requires $A_i$ and excludes every other $A_j$.
Thus $s_i/d\le\Pr(A_i)/(1-\Pr(A_i))$ and

$$
 d\prod_i(1+s_i/d)\le1. \tag{1}
$$

Expanding gives $H\ge e_3(s)/d$, impossible at equality with three
occupied branches. For two, $H$ is exactly the Harris covariance.
Disjointness in the zero case also follows from the section calculation.
If both increasing events depended on the same bit, both conditional
means would rise strictly, forcing positive covariance by conditioning
on that bit and applying Harris in both sections.

## Quantitative projection inequality

Choose any pairwise disjoint input blocks $R_i$. Write $D_i,T_i$
for the conditional probabilities of $D,S_i$ given block $R_i$, and
$G=\sum_i\mathbb E[D_i T_i]$. For $d>0$ and $0<\eta<1$ we have

$$
 \sum_i\log(1+s_i/d)
 \le\frac{-\log d}{1-\eta+\eta\log\eta}+\frac{G}{\eta d^2}. \tag{2}
$$

To prove this, let $B_i=\{D_i\le\eta d\}$, $p_i=\Pr(B_i)$ and
$q_i=\Pr(B_i\mid D)\le\eta p_i$. Each $B_i$ is increasing while
$D\cup S_i$ is decreasing. Harris and the bound off $B_i$ give

$$
 s_i\le p_i(d+s_i)+\mathbb E[D_i T_i]/(\eta d).
$$

Consequently $\log(1+s_i/d)\le-\log(1-p_i)+\mathbb E[D_i T_i]/(\eta d^2)$.
The relative entropy of the law conditioned on $D$ against the
original product is $-\log d$. By data processing and subadditivity
of entropy it dominates $\sum_i {\rm KL}(q_i\Vert p_i)$ for these
independent block tests under the original law. For Bernoulli laws,

$$
 {\rm KL}(q\Vert p)\ge {\rm KL}(\eta p\Vert p)
 \ge (1-\eta+\eta\log\eta)(-\log(1-p)),\qquad 0\le q\le\eta p.
$$

The second bound follows by comparing power series in $p$.
The linear coefficients agree. For $m\ge2$ the coefficient on the
left times $m$ is $1+(\eta^m-m\eta)/(m-1)$, at least
$1-\eta+\eta\log\eta$ by $\exp x\ge1+x$. This proves (2).

There is a boundary test for $G$. Let $x_{ij}$ be the probability
of a bottom-to-$i$ edge in coordinate $j$ of bias $p_j$. Then

$$
 G\le\sum_i\sum_{j\notin R_i}p_j(1-p_j)x_{ij}. \tag{3}
$$

Indeed condition on $R_i$, then reveal all other bits successively.
The product of the two conditional probabilities ends at zero.
At a split the drop in its expectation is $p_j(1-p_j)$ times the
decrease in bottom probability times the signed increase in
branch probability. The first factor after the variance lies in
$[0,1]$. The signed increase is at most the conditional probability
of a bottom-to-$i$ edge. Sum and average. Assigning each bit to
a largest $x_{ij}$ minimizes this upper bound. No smallness of
the individual sensitivities inside a block is needed. This choice
also gives $G\le\sqrt{2H}\sum_j\sqrt{p_j(1-p_j)}$, since
$(\sum_i x_{ij}-\max_i x_{ij})^2\le2\sum_{i<k}x_{ij}x_{kj}$
and we can apply the section identity separately to each bit.

In particular if $\max_i s_i=o(1)$ and $G=o(1)$, then
$\sum_i s_i\le-d\log d+o(1)$. For $d$ bounded below take $\eta$
slowly tending to zero and expand the left side of (2). If $d\to0$
use $H\ge0$ directly. The conclusion applies to the exactly-one
question by taking the bottom as no hits, branches as single hits
and top as multiple hits.

We have no dimension-free bound on $G$ from $H$ alone. In particular
this finite equality classification does not by itself pass to limits
of increasing images.

We believe this classification and projection criterion are new.
See the [dated comparison](../../PRIOR-WORK.md#branches-at-equality).
