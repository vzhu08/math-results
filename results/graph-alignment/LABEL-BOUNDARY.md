# Labeling lists at the square-root boundary

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 5 · Proposed proof

Use the [paired or Cartesian model](DENSE.md), including any prescribed split of the Cartesian lists. For independent $`G(n,p)`$ inputs assume $`p=n^{-1/2+o(1)}`$. Let $`N=\binom n2`$, $`\mu=Np^2`$, $`L=\log n`$, $`h=\log(n!)`$, and $`K=\min(\log M,h)`$ for $`M`$ comparisons. Define $`u\ge0`$ by

```math
J_\mu(\mu+u)=(\mu+u)\log(1+u/\mu)-u=K.
```

Then the maximum achievable **expected gain in overlap over $`\mu`$** is

```math
V=(1+o(1))(2n+u).
```

The same holds if each rule must be canonical. This connects the [small-tilt result](DENSE.md) to the full critical window and to its sparse side.

If $`K=o(\mu)`$, then $`u=(1+o(1))\sqrt{2\mu K}`$, with $`u=0`$ at zero. The claim follows from the small-tilt theorem since $`\kappa h\sim2n`$ and $`v\sim p`$. By subsequences suppose henceforth that $`K/\mu`$ is bounded below by a positive constant. Then

```math
a=\log(1+u/\mu)\gtrsim 1,\qquad a=o(L),\qquad
u\asymp\mu+u,\qquad a(\mu+u)=O(K).
```

Indeed $`K/\mu\le n^{o(1)}`$, and the equation in $`a`$ reads $`(a-1)e^a+1=K/\mu`$.

## Upper bound by conditional information

When $`M>n!`$ we may replace the comparisons by all fixed relative permutations for an upper bound. Let $`I`$ be the best index (ties broken deterministically) and $`R,T`$ the two output words in edge coordinates. All entropies use natural logarithms. We have $`H(I)\le K`$. Given $`I=i`$ with positive probability $`w_i`$, the input density relative to the original pair law is at most $`1/w_i`$. For fixed $`i`$ each output pair has at most $`(n!)^2`$ preimages of equal original mass. Hence

```math
\mathbb E_I D(P_{R,T\mid I}\Vert P_p^{\otimes 2N})\le2h+K,
\qquad
\mathcal I(R;T\mid I)\le K,
```

where $`P_p`$ is Bernoulli $`p`$. The second bound follows by data processing given the index, since for independent inputs $`\mathcal I(X;Y\mid I)\le H(I)`$ by the chain rule.

Read the paired bits in order, conditioning each time on the index and both pasts. Let $`x,y`$ be the two conditional success probabilities and $`j`$ the mutual information of the conditional pair. Summing and averaging $`d_p(x)+d_p(y)+j`$ gives the first divergence above by the chain rule. Summing and averaging $`j`$ gives at most $`\mathcal I(R;T\mid I)`$, since conditioning each marginal on the other past can only reduce its entropy.

We use this one-site bound, uniform over all couplings of two bits $`U,W`$ with marginals $`x,y`$. Write $`B=\log(1/p)`$, $`z=e^a-1`$ and $`q=a/(2(B-3a-2\sqrt B))`$. For large $`n`$,

```math
a\mathbb E[UW]\le j+q(d_p(x)+d_p(y))+(1+o(1))zp^2 .
```

To see it, assume $`x\ge y`$ and set $`r=\exp(-2a-\sqrt B)`$. If $`x\ge r`$, use $`d_p(x)\ge x(B+\log x-1)`$. For $`y\le x/2`$, the $`x`$ term alone pays $`ay`$. Otherwise both $`x,y`$ exceed or equal $`r/2`$, so the two terms together pay $`a(x+y)/2`$.

If $`x<r`$, the exponential bound relative to the product of the marginals gives

```math
a\mathbb E[UW]\le j+\log(1+zxy)\le j+z(x^2+y^2)/2.
```

The first inequality is nonnegativity of the divergence from the product law tilted by $`e^{aUW}`$. For $`x\le(1+1/B)p`$ its square contributes at most $`(1+o(1))zp^2/2`$. Otherwise $`d_p(x)\ge (x-p)^2/(2x)\ge x/(2(B+1)^2)`$ by integrating $`d_p''`$. Now $`zx\le e^{-\sqrt B}`$ and $`q\gtrsim1/B`$, so $`q d_p(x)`$ pays $`zx^2/2`$. The same argument applies to $`y`$.

In summing the one-site inequality write the information contribution as $`q(d_p(x)+d_p(y)+j)+(1-q)j`$. Since $`0<q<1`$ the expected overlap is at most

```math
\frac{2qh+K+(1+o(1))z\mu}{a}
=(2+o(1))n+\mu+u+o(u).
```

Here $`K+z\mu=a(\mu+u)`$ and $`2qh/a\sim h/B\sim2n`$. This proves the upper bound.

## A list on the unused coordinates

If $`u=o(n)`$ the [single labeling](DENSE.md) suffices. Pass to a subsequence with $`u\gtrsim n`$. There are two cases.

* If $`K=o(h)`$, use Case 2 of [the bias construction](DENSE.md), with fixed parameters giving a bias contribution arbitrarily close to $`2n`$ on that scale. Permute slots in each group and use all cross-group edges as the bulk. The number of slots per full group is $`n^{1-\delta+o(1)}`$ for fixed small $`\delta>0`$. The number of unused vertices outside full slots is $`O(n^{1-\delta}+n^\delta)`$.
* If $`K/h`$ stays bounded below, then $`u\gg n`$ since $`a=o(L)`$ and $`K\le au`$. Use all vertices as singleton slots in one permutation group, and all edges as bulk. There is no need for a bias term in this case.

In both cases write $`N'`$ for the number of bulk edges, $`\mu'=N'p^2`$. We have $`N'/N=1-O(n^{-\delta'})`$ for some $`\delta'>0`$. The bulk bits are independent Bernoulli $`p`$ and independent of the remaining output coordinates. Draw independent uniform lists from the indicated group on the two sides. Relative permutations are pairwise independent uniform. As in [the dense proof](DENSE.md), we can shorten the lists to have log number of comparisons $`K+O(1)`$ if necessary.

Fix $`0<\epsilon<1/2`$ and put

```math
m=\lceil\mu'+(1-\epsilon)u\rceil,\quad
b=\log(m/\mu'),\quad J=bm-m+\mu'.
```

Then $`m\asymp u\gtrsim n`$, $`b\gtrsim1`$, $`b=o(L)`$, $`bm=O(K)`$ and $`J\le(1-\epsilon/2)K`$ for large $`n`$. The last inequality follows by convexity at $`\mu+(1-\epsilon)u`$ and the fact that rounding and replacing $`\mu`$ by $`\mu'`$ change the rate by $`O(a+1)+o(m)=o(K)`$. For any fixed permutation the uncentered bulk overlap equals $`m`$ with probability

```math
\exp(-J+o(m))
```

by the binomial mass formula and Stirling, since $`m=n^{1+o(1)}`$ and $`m/N'\to0`$.

### Restricting vertex subsets

Put $`q_0=\lceil n/L^2\rceil/n`$. Call a comparison good if its bulk overlap is exactly $`m`$ and the overlapping edges inside each vertex subset of size $`qn`$, $`q\ge q_0`$, number at most

```math
m(q^2+Dq).
```

For $`K=o(h)`$ take $`D`$ a sufficiently large fixed constant. For the full group with $`K\gtrsim h`$ take $`D`$ any fixed positive constant, however small.

These restrictions hold with conditional probability tending to one. Given the total, overlapping edges are a uniform $`m`$-subset of the bulk. A fixed set has hypergeometric mean at most $`(1+o(1))q^2m`$ uniformly. For small $`q`$ the probability of exceeding the cap is at most $`(2eq/D)^{Dqm}`$ by the factorial moment bound (or the binomial Chernoff bound without replacement). This beats $`\binom n{qn}\le(e/q)^{qn}`$ and summation over sizes for small enough fixed cutoff if $`Dm/n`$ is sufficiently large. In the first case choose $`D`$ so that $`Dm/n>10`$ and $`D>4e`$, which also makes that bound suffice through $`q=1`$. In the second case $`m/n\to\infty`$ and for $`q`$ bounded away from zero the additive Hoeffding bound $`\exp(-\Omega_D(m))`$ with a constant also depending on the cutoff suffices even over $`2^n`$ subsets.

### Joint estimate with a growing tilt

For two comparisons let $`qn`$ be the number of fixed vertices of the relative change of permutation and $`rn`$ the number in two-cycles. Discard from the second overlap all terms duplicated from the first. There are $`F'`$ duplicates, with

```math
F'\ge q^2N'-O(n+N-N').
```

They correspond to pairs of fixed vertices and the individual transpositions. On joint goodness their overlap contribution is at most

```math
m(q^2+Dq)+rn/2+O_D(mq_0),
```

enlarging the set of fixed vertices to size $`q_0n`$ if needed. For the sum of the first overlap and retained second terms the [critical moment bound](THRESHOLD.md) at $`b`$ is

```math
\log\mathbb E e^{b\,\mathrm{sum}}
\le (2N'-F')p^2(e^b-1)+O(Np^3e^{4b}) .
```

Indeed in that proof the linear part uses $`e^{4p(e^b-1)d_i}-1=4p(e^b-1)d_i+O(p^2e^{2b})`$ for $`d_i\le2`$. The matching terms use $`e^{4p(e^b-1)^2}-1=O(pe^{2b})`$. Both hold since $`pe^{2b}=o(1)`$. Thus the error is $`n^{1/2+o(1)}=o(m)`$. Also $`bq_0=o(1)`$ and $`(n+N-N')p^2(e^b-1)=o(m)`$. Applying Chernoff, joint goodness has probability at most

```math
\exp\{-2J+q^2J+Dqbm+brn/2+o(m)\},
```

uniformly in $`q,r`$. Keeping the error on the $`m`$ scale matters when $`b`$ diverges.

### Agreement cost

For $`q+r\ge q_0`$ the probability of such fixed vertices and two-cycles in a uniform group element is at most

```math
\begin{cases}
\exp(-c(q+r)h) & \text{slot groups, some fixed }c>0,\\
\exp(-(1-o(1))(q+r/2)h) & \text{full group}.
\end{cases}
```

Here is a direct count. In the slot version the slot size $`f=|F|`$ is fixed, and the prescribed action within slots preserves vertex positions. Up to the deterministic unused vertices, the numbers of fixed slots and slots in swaps are $`k=(qn-o(n/L^2))/f`$ and $`\ell=rn/f`$ respectively, the subtracted quantity being the actual unused count. Choose those slots and their two types in at most $`\binom n{k+\ell}2^{k+\ell}`$ ways. Its log is $`O((k+\ell)\log L)`$ since $`q+r\ge q_0`$. In a group of $`s`$ slots with $`k_i`$ fixed and $`\ell_i`$ in swaps, there are at most $`s^{\ell_i/2}`$ ways to pair them and each specified action has probability at most $`(e/s)^{k_i+\ell_i}`$. Multiply over the groups, all with $`\log s\asymp L`$. This proves the first estimate. Taking $`s=n,f=1`$ with no unused vertices proves the second including the stated coefficients.

For $`q+r<q_0`$ the corrections to $`-2J`$ in the joint estimate are $`o(m)`$ since $`b=o(L)`$. For larger fractions in the slot case, $`bm=O(K)=o(h)`$ and $`bn=o(h)`$, so the agreement cost absorbs every displayed positive term. For the full group, $`q^2J\le q(1-\epsilon/2)h`$ and $`bm=O(h)`$, so choose $`D`$ small enough depending on $`\epsilon`$ and the lower bound on $`K/\mu`$. Since $`bn=o(h)`$, the cost again suffices. Summing over at most $`(n+1)^2`$ possibilities costs $`\exp(o(m))`$.

## From success to expectation

In the second moment ratio for the number of good comparisons the diagonal contributes at most $`\exp(J-K+o(m)+O(1))`$, which tends to zero. The remaining terms contribute at most $`\exp(o(m))`$ by the joint estimate. Cauchy–Schwarz and averaging give a fixed choice of lists whose bulk maximum $`Z`$ is at least $`m`$ with probability at least $`\exp(-o(m))`$.

As in [the concentration argument](THRESHOLD.md), this maximum of uncentered overlaps has upper tail at deviation $`w>0`$ bounded by

```math
\exp\{-w^2/[2(2\mathbb EZ+5w/6)]\}.
```

If $`\mathbb EZ`$ fell short of $`m`$ by a fixed positive fraction, this would give probability at most $`\exp(-\Omega(m))`$. Thus $`\mathbb EZ\ge m-o(m)`$. Choose the maximizing comparison using just the bulk. The expected bias from the remaining coordinates adds unchanged, exactly as in [the small-tilt proof](DENSE.md), which also supplies the final canonical derandomization. Let $`\epsilon`$ and the bias approximation error decrease to zero.
