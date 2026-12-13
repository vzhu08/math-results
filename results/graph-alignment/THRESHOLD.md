# The optimum and the number of good alignments in the critical window

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 2 · Proposed proof

**Novelty.** We believe the leading optimum in the critical window is new. [Comparison with prior work, 13 December 2026](../../PRIOR-WORK.md#critical-graph-alignment)

[Du, Gong and Huang, v2, pp. 6–7](https://arxiv.org/pdf/2307.06590v2#page=6) ask what happens at the transition between sparse and dense graph alignment, and discuss constant edge probabilities. Here is a first-order formula at every fixed point of that transition. The same proof strategy gives a count of good permutations for typical inputs. We treat online performance in a [second note](ONLINE.md) and sensitivity to perturbations in a [third](STABILITY.md). We do not determine the optimum achievable by arbitrary polynomial-time algorithms in the critical window.

## Statements

Write $`X,Y`$ for independent $`G(n,p)`$ graphs, $`E`$ for the unordered vertex pairs, $`N=|E|`$, $`L=\log n`$, $`H=nL`$ and $`v=p(1-p)`$. For a permutation $`\pi`$ let

```math
O_\pi=\sum_{e\in E} X_eY_{\pi e},\qquad
S_\pi=\sum_{e\in E}(X_e-p)(Y_{\pi e}-p).
```


The two scores differ by a quantity independent of $`\pi`$. Also, $`O_\pi-Np^2-S_\pi=p\sum_e(X_e+Y_e-2p)`$.

* **Critical.** Suppose $`np^2/L\to\lambda\in(0,\infty)`$. Use score $`W_\pi=O_\pi/H`$. Put $`a=\lambda/2`$ and $`I(t)=t\log(t/a)-t+a`$ on $`t\ge a`$.
* **Dense.** Suppose $`np^2/L\to\infty`$ and $`p\le1/2`$. Use score $`W_\pi=S_\pi/D`$ with $`D=v\sqrt{2NH}`$ and $`I(t)=t^2`$ on $`t\ge0`$. This includes fixed $`p`$. Complementing both graphs leaves $`S_\pi`$ unchanged, so the result also applies with $`1-p`$ in place of $`p`$. One can replace $`S_\pi`$ by $`O_\pi-Np^2`$ when $`p\le1/2`$, with a uniform $`o_{\mathbb P}(D)`$ change to the numerator by the variance formula.

Define $`t_h`$ by $`I(t_h)=h`$ on the indicated branch. In both regimes,

```math
\max_\pi W_\pi\ \longrightarrow\ t_1
```


in probability and in mean. For any fixed $`0<I(t)<1`$ on this branch,

```math
\frac1H\log\#\{\pi: W_\pi\ge t\}\ \longrightarrow\ 1-I(t)
```


in probability, allowing $`\log 0=-\infty`$. More generally, for any $`0<h\le1`$, there are deterministic families of at most $`\lceil e^{hH}\rceil`$ permutations whose maximum tends to $`t_h`$ in probability and in mean. This last threshold is sharp among families fixed before seeing either graph.

The [sparse algorithm](README.md) handles $`np\to\infty`$, $`np^2/L\to0`$. In the dense case with $`p\to0`$, the full optimum is already [Du, Gong and Huang, Theorem 1.1(ii)](https://arxiv.org/pdf/2307.06590v2#page=3). We use their second moment strategy for permutation pairs. The main change in the critical window is to bound the contribution of every possible agreement set before taking that moment.

## Single permutations and upper bounds

For fixed $`t`$ in the interior of the branch,

```math
\Pr(W_\pi\ge t)=\exp\{-I(t)H+o(H)\}.
```


In the critical case $`O_\pi`$ is binomial with parameters $`N,p^2`$. Chernoff at $`\theta=\log(t/a)`$ gives the upper bound. Stirling's formula at $`\lceil tH\rceil`$ gives the same exponent, since $`H/N\to0`$ and $`Np^2\sim aH`$.

In the dense case the centered summands are independent, bounded by one in absolute value, with variance $`v^2`$. Their total log moment generating function at $`s=o(1)`$ is

```math
\psi(s)=Nv^2 s^2(1+O(|s|))/2.
```


The derivatives are $`Nv^2(s+O(s^2))`$ and $`Nv^2(1+O(|s|))`$, by Taylor expansion and the same absolute bound. Take $`s=t\sqrt{2H/(Nv^2)}=o(1)`$ for the upper bound. For the lower bound, tilt by the same formula with $`t+\epsilon`$ in place of $`t`$. Under the tilt, $`W_\pi`$ has mean $`t+\epsilon+o(1)`$ and variance $`O(1/H)`$. Restrict to $`[t,t+2\epsilon]`$, undo the tilt and let $`\epsilon`$ decrease to zero.

These estimates give the upper bounds by a union bound and Markov's inequality since $`\log(n!)=H+O(n)`$. For the expected maximum, use the same exponential estimates at $`t_h`$ and $`\exp(\max_i z_i)\le\sum_i\exp(z_i)`$, followed by Jensen. In the critical case this gives $`(h+a(e^\theta-1))/\theta=t_h`$ as the limiting upper bound. In the dense case it gives $`(h+t_h^2)/(2t_h)=t_h`$.

## Critical case, restricting the common part

Call a permutation good at $`t`$ if $`O_\pi=\lceil tH\rceil`$ and every set of vertices $`A`$ satisfies

```math
\sum_{e\subset A} X_eY_{\pi e}\le
\big(t(|A|/n)^2+L^{-1/4}\big)H.
```


Conditionally on this total, the overlapping edges are a uniform subset of $`E`$. For each $`A`$ the count is hypergeometric with mean at most $`(|A|/n)^2\lceil tH\rceil`$. The sampling-without-replacement Hoeffding bound gives failure probability $`\exp(-\Omega(H/\sqrt L))`$ for each set. Even after a union over $`2^n`$ choices, this tends to zero. The probability of goodness therefore still has exponent $`-I(t)H+o(H)`$.

Fix $`\pi,\rho`$ agreeing on $`qn`$ vertices. Terms with $`\pi e=\rho e`$ occur for pairs of these vertices and for two-cycles of $`\pi^{-1}\rho`$. The latter contribute at most $`n/2`$. Discard all such terms from the second overlap. On simultaneous goodness the sum $`U`$ of the first and the retained second terms satisfies

```math
U\ge ((2-q^2)t-o(1))H,\qquad m=(2-q^2)N+O(n),
```


where $`m`$ counts the terms. The [finite trimming inequality](TRIMMING.md) explains this step in ordered-pair notation.

We give the moment bound in a form useful also for perturbations. In the second sum one may replace $`X`$ by $`X'`$ where the pairs $`(X_e,X'_e)`$ are independent across $`e`$, have Bernoulli $`p`$ marginals and are independent of $`Y`$. For fixed $`\theta>0`$, $`z=e^\theta-1`$, we have

```math
\log\mathbb E e^{\theta U}\le mp^2 z + O_\theta(Np^3).
```


Indeed, condition on $`Y`$. A row $`e`$ with two distinct output indices $`i,j`$ gives a factor at most

```math
1+pz(Y_i+Y_j)+pz^2Y_iY_j
\le\exp\{pz(Y_i+Y_j)+pz^2Y_iY_j\}.
```


A single term gives only its linear part in the exponent. In the sum of exponents the linear part is $`A=pz\sum d_iY_i`$ with $`d_i\le2`$ and $`\sum d_i=m`$. The pairs $`\{i,j\}`$ form a loopless multigraph of maximum degree two, so greedily color the edges into three matchings. Let $`B_1,B_2,B_3`$ be the corresponding sums of $`pz^2Y_iY_j`$. Hölder bounds the log moment by

```math
\tfrac14\log\mathbb E e^{4A}+
\tfrac14\sum_{\ell=1}^3\log\mathbb E e^{4B_\ell}.
```


The first term is at most $`mp^2z+O_\theta(Np^3)`$ by independence and $`e^{4pzd_i}-1=4pzd_i+O_\theta(p^2)`$. Each of the other terms is $`O_\theta(Np^3)`$ because the products within a matching are independent Bernoulli $`p^2`$. This proves the bound, uniformly in the two permutations and the couplings.

Since $`Np^3=o(H)`$, Chernoff at $`\theta=\log(t/a)`$ gives

```math
\Pr(\pi,\rho\text{ both good})\le
\exp\{-(2-q^2)I(t)H+o(H)\}.
```


For clarity, the absolute error in the exponent divided by $`H`$ in this upper estimate is at most a constant depending only on $`a,t`$ times

```math
L^{-1/4}+1/L+|Np^2/H-a|+Np^3/H.
```


The first two terms allow for the cap and all possible transpositions. This uniform bound applies at $`q=0`$ and $`q=1`$ too. The truncation prevents the common terms from supplying an atypically large share of both scores.

## Dense case, two permutations

Here use goodness $`S_\pi\ge tD`$ without truncation. With $`F=\#\{e:\pi e=\rho e\}=q^2 N+O(n)`$ we have

```math
\Pr(\pi,\rho\text{ both good})\le
\exp\{-2t^2H/(1+q^2)+o(H)\}.
```


We again allow the second score to use $`X'`$ as above. Condition on $`Y`$ and write $`B_i=Y_i-p`$. The sum of the scores consists of independent mean-zero terms of magnitude at most two. Its conditional variance $`V`$ satisfies

```math
V=\sum_e \left[v(B_{\pi e}^2+B_{\rho e}^2)+2c_eB_{\pi e}B_{\rho e}\right],
\qquad c_e=\operatorname{Cov}(X_e,X'_e).
```


Since $`|c_e|\le v`$, $`\mathbb E V\le2v^2(N+F)`$. Changing one bit of $`Y`$ affects at most two summands, by $`O(v)`$ in all. At $`s=o(1)`$, $`s>0`$, the conditional log moment generating function is at most $`uV`$ with $`u=s^2(1+O(s))/2`$ by Taylor expansion. The bounded differences exponential inequality applied to $`V`$ gives

```math
\log\mathbb E e^{uV}\le u\mathbb E V + O(Nv^2u^2).
```


Take $`s=tD/(v^2(N+F))=o(1)`$. Applying the exponential bound to the sum at $`2tD`$ proves the claim. If $`c_e\le(1-\xi)v`$ for every $`e`$, with fixed $`0\le\xi\le1`$, the same argument uses $`(1-\xi)F`$ in place of $`F`$.

## From the second moment to typical inputs

Take $`m_0=\lceil e^{hH}\rceil`$ independent uniform permutations, independent of the graphs. Count the good ones with multiplicity at a fixed level $`t`$ such that $`0<I(t)<h`$. In fact pairwise independence of these permutations suffices. For two different indices the probability of agreement on at least $`k`$ vertices is at most $`1/k!`$ by a union over the specified vertices. This is at most $`\exp(-qH+O(n))`$ for $`k=qn`$, uniformly.

In the ratio of the second moment to the squared first moment the diagonal contributes $`\exp((I(t)-h)H+o(H))`$. For different indices the contribution of agreement fraction $`q`$ is at most $`\exp(o(H))`$ times

```math
\begin{cases}
\exp\{(q^2 I(t)-q)H\} &\text{critical},\\
\exp\{(2q^2 I(t)/(1+q^2)-q)H\} &\text{dense}.
\end{cases}
```


Both displayed exponents are nonpositive for $`0\le q\le1`$. Summing over $`n+1`$ possibilities and using Cauchy–Schwarz gives success probability at least $`\exp(-o(H))`$. By averaging, some fixed family has at least this success probability over the input graphs. This argument also works with the threshold $`h=1`$.

To strengthen the probability, use the **uncentered** maximum $`Z`$ over this fixed family. Setting one edge bit to zero decreases $`Z`$ by at most one. The sum of these decreases is at most $`2Z`$, by using a maximizing permutation as witness. By [Boucheron, Lugosi and Massart, Theorem 1](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/690/690-2335-1-PB.pdf#page=3), and the variance bound from Efron–Stein,

```math
\Pr(Z\ge\mathbb EZ+u)\le
\exp\{-u^2/[2(2\mathbb EZ+5u/6)]\},\qquad
\operatorname{Var}Z\le2\mathbb EZ.
```


In the critical case $`\mathbb EZ=O(H)`$ by the upper bound already proved. A fixed shortfall below $`tH`$ by a positive multiple of $`H`$ would make the success probability at most $`\exp(-\Omega(H))`$. Thus $`\mathbb EZ\ge tH-o(H)`$ and the variance bound gives the lower bound in probability.

In the dense case $`\mathbb EZ\le Np^2+O(D)=O(Np^2)`$. For any fixed $`\epsilon>0`$, Bernstein's inequality gives

```math
\Pr\left(\left|p\sum_e(X_e+Y_e-2p)\right|>\epsilon D\right)
\le \exp(-\Omega_\epsilon(H)).
```


Indeed $`D^2/(Np^3)\gtrsim H`$ and $`D/p\gg H`$. Thus $`Z\ge Np^2+(t-\epsilon)D`$ still has probability at least $`\exp(-o(H))`$. Since $`D^2/(Np^2)\gtrsim H`$, the same upper-tail argument gives $`\mathbb EZ\ge Np^2+(t-o(1))D`$ on letting $`\epsilon`$ decrease. The variance bound and the common centering correction prove the desired lower bound in probability.

Letting $`t`$ approach $`t_h`$ and taking a diagonal sequence of fixed families proves the assertion, including convergence in mean by the expectation bounds and convergence in probability. Repetitions in a family can be removed.

Finally, for $`I(t)<h<1`$ uniformly relabel $`Y`$ once before using the fixed family at rate $`h`$. Success at $`t`$ still has probability tending to one. Conditional on the original graphs, each tested permutation is marginally uniform, so success probability is at most $`m_0`$ times the fraction attaining $`t`$. This fraction must therefore be at least $`1/(2m_0)`$ with high probability. Let $`h`$ decrease to $`I(t)`$ to obtain the lower count bound.
