# A staircase for online matching of sparse random graphs

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics)

13 December 2026 · Graph alignment, version 4 · Proposed proof

Use the [online model](ONLINE.md) with independent $`X,Y\sim G(n,p)`$. The whole second graph $`Y`$ is visible. Each new vertex of $`X`$ reveals just its edges to preceding vertices, in fixed arrival order. Greedy chooses the remaining image that maximizes the number of new common edges, breaking ties by label. Write $`Z`$ for its final overlap and $`Z_A`$ for that of any online rule, whose coins cannot anticipate the unrevealed edges.

[Ding, Du and Gong](https://arxiv.org/abs/2210.07823) give the sparse offline scale, and [Du, Gong and Huang, v2, pp. 4–5](https://arxiv.org/pdf/2307.06590v2#page=4) discuss greedy matching and define the online threshold problem. The integer steps below concern irrevocable decisions. The [offline algorithm](README.md) can match several vertices at once and attains the higher optimum.

## Statements

Suppose $`p=n^{-\alpha+o(1)}`$ for fixed $`1/2<\alpha<1`$. Put $`\beta=2\alpha-1`$, $`\mu=np^2`$, $`L=\log n`$ and $`H=nL`$. The [offline optimum](README.md) divided by $`n`$ tends to $`1/\beta`$. Define $`g_n`$ as follows.

* If $`1/\beta`$ is not an integer, $`g_n=\lfloor1/\beta\rfloor`$.
* If $`1/\beta=j`$ is an integer (necessarily at least two), put $`\lambda_n=n\mu^j`$. Then

```math
g_n=j-1+\int_0^1\left(1-\exp\left[-\lambda_n(1-x)x^j/j!\right]\right)\,dx.
```


For every $`\epsilon>0`$, $`Z/n-g_n`$ converges to zero in probability and $`\Pr(Z_A/n>g_n+\epsilon)=o(1)`$ uniformly in the choice of rule. This includes sequences on which $`\lambda_n`$ oscillates. In particular at $`p=n^{-3/4}`$ the limiting online score per vertex is $`1+\int_0^1(1-e^{-(1-x)x^2/2})\,dx`$, while the offline value is two. The first value is approximately $`1.040500593`$, by integrating the alternating exponential series. Its $`i`$th correction to one is $`(-1)^{i+1}(2i)!/(2^i(3i+1)!)`$. The eighth and ninth partial sums give the stated rounding.

Here are sharp upper-tail rates. All the conclusions also hold conditionally on any sequence of second graphs from explicitly specified sets of probability tending to one. Write $`\Pr_Y`$ for probability given $`Y`$. The following logarithmic asymptotics refer to that conditional probability. They do not claim the same exponential rate after averaging over atypical $`Y`$.

**Speed $`H`$.** Let $`f`$ be the piecewise linear interpolation on the nonnegative integers of $`f(d)=(\beta d-1)_+`$. For every fixed $`t\ge0`$,

```math
\frac1H\log\Pr_Y(Z\ge tn)\ \longrightarrow\ -f(t).
```


For every online rule the corresponding upper limit is at most $`-f(t)`$, uniformly over the rules.

**Speed $`n`$ at an integer step.** If $`\lambda_n\to\lambda\in(0,\infty)`$ and $`1/\beta=j`$, put

```math
b(x)=1-e^{-\lambda(1-x)x^j/j!},\qquad
\Psi(s)=\int_0^1\log(1+b(x)(e^s-1))\,dx.
```


For $`\int_0^1b(x)\,dx<a<1`$,

```math
\frac1n\log\Pr_Y(Z\ge (j-1+a)n)\ \longrightarrow\
-\sup_{s\ge0}\{sa-\Psi(s)\}.
```


Again every online rule satisfies the corresponding uniform upper bound.

## Which second graphs suffice?

Write $`B`$ for a constant so large that the following first two properties hold with high probability. Require

1. maximum degree at most $`Bnp`$,
2. every disjoint pair of vertex sets has edge count within $`B n\sqrt{np}`$ of its mean,
3. for each integer $`1\le l\le\lfloor\log L\rfloor`$,

```math
\sum_{u\ne v}\binom{|N(u)\cap N(v)|}{l}\le L n^2\mu^l.
```


The first two follow by binomial tails, using $`np=n^{1-\alpha+o(1)}`$ and a union bound over at most $`3^n`$ disjoint pairs. The third follows from Markov and a union bound since each full codegree is binomial with parameters $`n-2,p^2`$. All estimates below are uniform for such $`Y`$.

## A fresh vertex

At an arrival with $`k`$ predecessors take any set $`J`$ of $`k`$ used images and any previous assignment. Write $`x=k/n`$. The new edge indicators indexed by $`J`$ are independent Bernoulli $`p`$ bits, also conditional on that history. Let $`W`$ be the largest available increment. For fixed $`d\ge1`$ and fixed $`\gamma\le x\le1-\gamma`$ with $`\gamma>0`$, count witnesses consisting of an unused candidate $`v`$ and a set of $`d`$ of its neighbors in $`J`$, all of whose new bits equal one. Their number $`U`$ has mean

```math
m_d=p^d\sum_{v\notin J}\binom{|N(v)\cap J|}{d}
=(1+o(1))\frac{(1-x)x^d}{d!}\,n\mu^d.
```


Indeed by property 2 all but $`o(n)`$ candidate degrees into $`J`$ differ from $`kp`$ by at most $`(np)^{3/4}`$, uniformly. Property 1 bounds the exceptional contribution.

The event $`W\ge d`$ is $`U>0`$. The sum $`\Delta`$ of joint probabilities over distinct ordered witnesses sharing a bit is $`o(m_d)+o(m_d^2)`$. To see this, for $`1\le l\le d`$ and different candidates, the contribution from exactly $`l`$ shared bits is at most

```math
O_d\left(L n^2\mu^l (Bnp)^{2(d-l)}p^{2d-l}\right)
=O_{B,d,\gamma}(m_d^2 L/(np)^l).
```


Use property 3 to choose the shared bits. For one candidate with two distinct sets, $`1\le l<d`$, the corresponding bound is $`O_{B,d}(n\mu^{2d-l})=o(m_d)`$.

Consequently, uniformly along the indicated limits,

```math
\Pr_Y(W\ge d\mid\text{history})=
\begin{cases}
(1+o(1))m_d & m_d\to0,\\
1-e^{-m_d}+o(1) & m_d\text{ bounded above and away from zero},\\
1-o(1) & m_d\to\infty .
\end{cases}
```


The small case uses the first two inclusion-exclusion terms, with disjoint-bit pairs contributing at most $`m_d^2`$. The large case uses $`\operatorname{Var}U\le m_d+\Delta`$. For the middle case, [Janson's inequality](https://yufeizhao.com/pm/fa20/probmethod_notes.pdf#page=90) gives $`\Pr(U=0)\le e^{-m_d+\Delta/2}`$, while positive association of the decreasing failure events gives $`\Pr(U=0)\ge(1-p^d)^{m_d/p^d}`$.

In particular the estimates give $`\Delta=O_{B,d,\gamma}(m_d\mu+m_d^2 L/(np))`$, including witnesses with identical bit sets at different candidates. Cauchy–Schwarz gives the lower bound $`(1-o(1))m_d/(1+m_d)`$ without any convergence assumption on $`m_d`$.

At **all** times and all positive integers $`d`$ we have the simpler bound

```math
\Pr_Y(W\ge d\mid\text{history})\le\min(1,n(B\mu)^d/d!).
```


This follows by counting the same witnesses with the degree bound alone. It provides bounded conditional second moments and bounded exponential moments for each fixed real argument, since $`\mu=n^{-\beta+o(1)}`$. For example, after any fixed $`d_0>2/\beta`$ the geometric factor beats every fixed exponential for large $`n`$.

## Typical scores

In the noninteger case the middle-step increments $`W`$ equal $`\lfloor1/\beta\rfloor`$ with probability tending to one. In the integer case take any subsequence along which $`\lambda_n`$ has a limit in $`[0,\infty]`$. With probability tending to one the increment is $`j-1`$ or $`j`$, and its conditional probability of being $`j`$ differs from $`1-\exp(-\lambda_n(1-x)x^j/j!)`$ by $`o(1)`$. These statements are uniform on each fixed middle interval. The exponential moment bounds give the corresponding statements for conditional means.

For any rule, its actual increment is at most the available $`W`$ for its own assignment. Along that rule the sum of the available maxima minus their conditional expectations has variance $`O(n)`$ by martingale orthogonality. End intervals of length $`\gamma n`$ each contribute $`O(\gamma n)`$ in conditional expectation. Use Riemann sums in the middle, then let $`\gamma`$ decrease to zero. The subsequence argument also covers $`\lambda_n`$ tending to infinity, since the integrand then tends to one away from the endpoints. Greedy attains all its own maxima. This proves the typical claims.

## The two upper-tail speeds

At speed $`H`$, for fixed $`0\le s<\beta`$ the all-time bound gives

```math
\mathbb E_Y[e^{sLW}\mid\text{history}]
\le \exp\{L(\sup_{d\ge0,\ d\text{ integral}}(sd-f(d))+o(1))\}.
```


Indeed use the bound termwise. Above a sufficiently large constant cutoff the sum is bounded by a geometric tail with terms at most $`n^{1-(\beta-s)d/2}`$. Iterate conditional expectation over arrivals and apply Chernoff. Optimizing over $`s`$ gives the upper bound $`-f(t)`$, because the interpolation is convex with slopes between zero and $`\beta`$, and the last slope is approached from below.

For the greedy lower bound prescribe integer targets on the middle steps only. Let their average be $`t/(1-2\gamma)`$ up to rounding, using the adjacent integers in proportions giving total at least $`\lceil tn\rceil`$ (use the actual middle length for rounding). For each target $`d>0`$, the fresh-vertex estimate gives conditional success probability at least $`n^{-f(d)-o(1)}`$, even after earlier successes. Zero is free. Multiplying these bounds gives a lower exponent at least $`-(1-2\gamma)f(t/(1-2\gamma))`$. Let $`\gamma`$ decrease to zero.

In the integer case with $`0<\lambda<\infty`$, the conditional log moment generating function of $`W-(j-1)`$ at fixed real $`s`$ is $`\log(1+b(x)(e^s-1))+o(1)`$ uniformly on middle steps by the one-step estimates and exponential moment control. On end intervals it is bounded in absolute value by a constant, by Jensen and the same moment control. Iterating upper and lower bounds for each history and then shrinking the end intervals gives

```math
n^{-1}\log\mathbb E_Y e^{s(Z-(j-1)n)}\longrightarrow\Psi(s).
```


For $`s\ge0`$ the upper bound holds for any online rule, proving its stated Chernoff bound. For greedy, $`\Psi`$ is smooth and strictly convex, with $`\Psi'(0)=\int b`$ and $`\Psi'(+\infty)=1`$. Tilt by the positive $`s`$ with $`\Psi'(s)=a+\eta`$ for small $`\eta>0`$. Under that tilt $`(Z-(j-1)n)/n`$ lies in $`[a,a+2\eta]`$ with probability tending to one, by Chernoff at $`s\pm h`$ and differentiability for small $`h>0`$. Undoing the tilt gives a lower exponent of $`\Psi(s)-s(a+2\eta)`$. Let $`\eta`$ decrease to zero.

This is a written probability argument, reviewed separately by an AI session. There is no formal verification of the rate statements or peer review. The performance with lookahead and the online optimum for bounded expected degree are separate questions.
