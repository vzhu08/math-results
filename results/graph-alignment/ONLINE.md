# What can a matcher do online?

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 2 · Proposed proof

Use the [notation and the two regimes of the optimum theorem](THRESHOLD.md). The matcher knows all of $`Y`$. At each arrival it sees the new vertex of $`X`$ and its edges to earlier vertices. It must immediately and irrevocably choose an unused image in $`Y`$. It can randomize independently of future edges. This is the online model of [Du, Gong and Huang, v2, pp. 4–5](https://arxiv.org/pdf/2307.06590v2#page=4), with the arrival order fixed in advance.

**Greedy** chooses the image giving the most new common edges, breaking ties by smallest label. This deterministic rule takes $`O(n^3)`$ time and needs no density estimate.

## Sharp thresholds

In the **critical window** let $`r(a)>a`$ be the unique solution of

```math
r\log(r/a)-r+a=1 \quad(a>0),\qquad r(0)=0.
```


Then the greedy overlap divided by $`H=n\log n`$ converges in probability to

```math
G(\lambda)=\int_0^1 r(\lambda x)\,dx.
```


No online rule can exceed this value by any fixed positive amount except with probability at most $`\exp(-\Omega(H))`$. This is a bound for each rule, uniform in the choice of rule. Different rules need not succeed or fail on the same inputs. The [unrestricted limit](THRESHOLD.md) is $`r(\lambda/2)`$. The gap is strict for every $`\lambda>0`$. Indeed $`r(a)=\inf_{\theta>0}(1+a(e^\theta-1))/\theta`$, and the unique minimizing $`\theta=\log(r(a)/a)`$ varies strictly with $`a`$.

In the **dense regime** the greedy centered score $`S_\pi/D`$ converges in probability to

```math
\int_0^1\sqrt{2x}\,dx=\sqrt{8/9}.
```


Again the upper tail for any online rule beyond this value by a fixed amount is $`\exp(-\Omega(H))`$. [Theorem 1.4 of Du, Gong and Huang](https://arxiv.org/pdf/2307.06590v2#page=5) gives the dense online upper bound for $`p=o(1)`$ and achievability for $`p\le(\log n)^{-4}`$ in that regime. Here the greedy lower bound and online upper bound apply throughout $`np^2\gg\log n`$, $`p\le1/2`$, in particular for constant $`p`$. For $`p>1/2`$ one can apply this result to the two complements if their density is in range.

For comparison across the window, subtract the chance overlap from both optima. The ratio

```math
\frac{G(\lambda)-\lambda/2}{r(\lambda/2)-\lambda/2}
```


tends to $`1`$ as $`\lambda\downarrow0`$ and to $`\sqrt{8/9}`$ as $`\lambda\to\infty`$. To see this, $`r(a)\sim1/\log(1/a)`$ at zero and $`r(a)-a\sim\sqrt{2a}`$ at infinity by substitution in the defining equation. Also $`r(a)-a`$ is increasing, by the displayed infimum. Apply dominated convergence using the endpoint $`x=1`$ for domination.

## An upper bound with the whole second graph visible

Partition the time interval into a fixed number of equal blocks. In a block of $`m`$ arrivals, write $`k`$ for the number of earlier vertices at each arrival and $`\bar k`$ for its block average. Let $`d_j`$ count neighbors of a proposed unused image $`j`$ in the earlier image set at that step. Write $`d_*`$ for this count at the chosen image. Regardless of the choices, the block sum of $`d_*`$ counts the edges in the final image prefix minus those in the initial prefix. With failure probability $`\exp(-\Omega(H))`$,

```math
\sum_{\rm block} d_*=(1+o(1))m\bar k p
```


simultaneously for all choices. Indeed, all possible prefix pairs are covered by at most $`3^n`$ ordered partitions. The count for a fixed pair is binomial with mean $`\Theta(n^2p)`$, which dominates $`H`$. Use Chernoff with a vanishing relative tolerance whose square times $`n^2p`$ still dominates $`H`$.

Write $`T_j`$ for the score increment proposed at image $`j`$, raw in the critical case, centered in the dense case. Given the history and $`Y`$, let $`K_j(s)=\log\mathbb E[e^{sT_j}\mid\text{history},Y]`$. For $`s>0`$ the chosen increment satisfies

```math
\mathbb E[\exp(s T_*-K_*(s))\mid\text{history},Y]\le n,
```


by bounding the selected term by the sum over choices. Here $`K_*(s)`$ is the precomputed value for the chosen index. Iteration and Markov give, except with probability at most $`e^{-\epsilon m L}`$,

```math
s\sum_{\rm block} T_* \le (1+\epsilon)mL+\sum_{\rm block}K_*(s).
```


In the critical case $`K_j(s)=d_j\log(1+p(e^s-1))`$. For a block with $`\bar k/n\to x>0`$, divide the last inequality by $`s m L`$ and take $`s=\log(r(\lambda x)/(\lambda x))`$. The bound on the block average in units of $`L`$ is $`r(\lambda x)+\epsilon/s+o(1)`$.

In the dense case,

```math
K_j(s)\le (1+O(s))\frac{s^2 v}{2}\big((1-2p)d_j+kp^2\big)
```


for $`s=o(1)`$ by the bounded-summand expansion in the [optimum proof](THRESHOLD.md). The average parenthesis is $`(1+o(1))\bar k v`$. Use $`s=\sqrt{2L/(\bar k v^2)}=o(1)`$. Thus the block average is at most $`(1+\epsilon+o(1))v\sqrt{2\bar k L}`$. For both regimes take enough fixed blocks and then small enough fixed $`\epsilon`$ to approximate the indicated integral to any prescribed accuracy. This proves the exponential bounds.

## Uniform properties of the second graph

Fix $`\gamma>0`$ small and consider $`\gamma n\le k\le (1-\gamma)n`$. For any previous image set $`J`$ of size $`k`$, use candidate rows outside $`J`$ satisfying

```math
|d_j-kp|\le L^{1/4}\sqrt{np}.
```


Call this set $`C`$. With probability tending to one in $`Y`$, it omits $`o(n)`$ candidates uniformly in $`J`$. Indeed, for every two disjoint sets the edge count differs from its mean by at most $`C_0 n\sqrt{np}`$ for an absolute constant $`C_0`$, by Bernstein and a union bound over $`3^n`$ choices. Apply this to $`J`$ and the two sets of exceptional rows of each sign.

Use $`B_{ji}=Y_{ji}-p`$ off the diagonal and $`B_{jj}=0`$. Uniformly in the column set $`J`$, all but $`O(n L^3)`$ ordered row pairs have

```math
\left|\sum_{i\in J}B_{ji}B_{\ell i}\right|\le np/L
```


with probability tending to one in $`Y`$. To prove this, write $`P_J`$ for coordinate projection. The sum of the squared inner products is $`\operatorname{tr}((B P_J B)^2)\le\operatorname{tr}(B^4)`$ since $`0\le B P_J B\le B^2`$ in positive semidefinite order. Equivalently, compress $`B^2`$ to its $`J`$ by $`J`$ submatrix and bound its squared Frobenius norm by the full one. In the fourth trace expansion, an edge used only once gives expectation zero. The walks using one or two distinct edges have total expected contribution $`O(n^2p+n^3p^2)`$. Markov therefore gives $`\operatorname{tr}(B^4)\le n^3 p^2 L`$ with high probability. These two properties apply to adaptively chosen sets, with no conditioning cost.

## One arrival, conditional on the history

Fix any such $`Y,J`$ and any assignment of earlier vertices. Reindex the fresh independent Bernoulli $`p`$ edge bits as $`X_i`$, $`i\in J`$. Set $`\mu=np^2`$. In the critical case $`T_j=\sum_i X_iY_{ji}`$. In the dense case $`T_j=\sum_i(X_i-p)B_{ji}`$. For fixed $`0<\epsilon<1`$ define the target $`u`$ and its exponent $`b`$ by

* **Critical.** Put $`a_k=kp^2/L`$ and $`w=a_k+(1-\epsilon)(r(a_k)-a_k)`$. Use $`u=wL`$ and $`b=w\log(w/a_k)-w+a_k`$.
* **Dense.** Use $`u=(1-\epsilon)v\sqrt{2kL}`$ and $`b=(1-\epsilon)^2`$.

The exponents stay in a compact subinterval of $`(0,1)`$ for these middle steps. Uniformly on $`C`$ we have

```math
\Pr(T_j\ge u)=n^{-b+o(1)},\qquad
\Pr(T_j\ge u,\ T_\ell\ge u)\le n^{-2b+o(1)}
```


where the second estimate uses a nonexceptional pair from the inner product bound.

For the first assertion in the critical case, $`T_j`$ is binomial with mean $`pd_j=(a_k+o(1))L`$. Apply Stirling at $`\lceil u\rceil`$ and Chernoff as before. For the joint bound, the number of common neighbors of the two rows within $`J`$ is

```math
c_{j\ell}=kp^2+p(d_j-kp+d_\ell-kp)+\sum_{i\in J} B_{ji}B_{\ell i}.
```


Thus $`pc_{j\ell}=o(L)`$ for nonexceptional pairs. The log moment of the sum at $`s=\log(w/a_k)`$ is at most $`p(d_j+d_\ell)(e^s-1)+pc_{j\ell}(e^s-1)^2`$, proving the estimate.

In the dense case the variance of $`T_j`$ is $`v((1-2p)d_j+kp^2)=(1+o(1))kv^2`$, and the covariance for good pairs is $`o(kv^2)`$. The independent summands are bounded in magnitude by one for individual scores, two for their sum. The same exponential tilting argument as for [single permutations](THRESHOLD.md), with speed $`L`$, yields the marginal estimate because $`kv^2\gg L`$. Chernoff for the sum at $`s=u/(kv^2)`$ gives the pair estimate.

Here is an explicit uniformity check on the marginal estimate. At middle steps $`k/n\in[\gamma,1-\gamma]`$. Put $`\omega=L^{-1/4}+(L/(nv^2))^{1/4}`$ in the dense case. The relative variance error on $`C`$ is $`O_\gamma(L^{1/4}/\sqrt{np})=o(\omega)`$, and $`u/(kv^2)=o(\omega)`$. Tilting at $`(1+\omega)u/(kv^2)`$ places the mean between $`(1+\omega/2)u`$ and $`(1+3\omega/2)u`$ for all large $`n`$. The tilted variance is $`O(kv^2)`$. Thus the tilt assigns probability $`1-O_\gamma(1/(\omega^2 L))`$ to $`[u,(1+2\omega)u]`$, and undoing it gives the claimed lower bound. In the critical case $`a_k`$ stays in a fixed compact subset of $`(0,\infty)`$, while the error in $`pd_j/L`$ is at most $`pL^{1/4}\sqrt{np}/L=o(1)`$ and $`u^2/d_j=o(1)`$. This gives the same uniformity in Stirling's calculation.

Count the candidates attaining $`u`$. The mean is $`n^{1-b+o(1)}`$. The exceptional ordered pairs, diagonal included, contribute at most $`O(n L^3)n^{-b+o(1)}`$ to the second moment, negligible compared with the mean squared. The remaining pairs cost at most $`n^{o(1)}`$ times the mean squared. Therefore

```math
\Pr(\max_{j\in C}T_j\ge u)\ge n^{-o(1)}.
```


It is important to strengthen this bound without assuming that the remaining rows after greedy deletion are independent.

## Concentration and completion

Write $`R_j=\sum_{i\in J}X_iY_{ji}`$. The uncentered maximum $`Z=\max_{j\in C} R_j`$ has mean $`O(\mu)`$, by the exponential bound at parameter one and $`\mu\gtrsim L`$. Deleting one fresh bit changes $`Z`$ by at most one and the sum of the decrements is at most $`Z`$. Thus the [self-bounding and variance inequalities](THRESHOLD.md) apply with coefficient one.

In the critical case a fixed shortfall of the mean below $`u`$ on scale $`L`$ would make the displayed success probability at most $`n^{-\Omega(1)}`$. Hence $`\mathbb E Z\ge u-o(L)`$ and the variance bound gives $`Z\ge u-\epsilon L`$ with probability tending to one.

In the dense case put $`s_0=v\sqrt{nL}`$. Uniformly in $`C`$,

```math
R_j=kp^2+T_j+p\sum_{i\in J}(X_i-p)+p(d_j-kp),
\qquad p|d_j-kp|=o(s_0).
```


For every fixed $`\tau>0`$ the common random correction exceeds $`\tau s_0`$ in absolute value with probability at most $`n^{-\Omega_\tau(1)}`$, by Bernstein. So $`Z\ge kp^2+u-2\tau s_0`$ with probability at least $`n^{-o(1)}`$. Since $`s_0^2\asymp \mu L`$ and $`s_0=o(\mu)`$, a further shortfall of $`\tau s_0`$ in its mean is excluded by the self-bounding upper tail. The variance bound then gives $`Z\ge kp^2+u-4\tau s_0`$ with high probability.

The actual greedy rule maximizes the raw score over **all** candidates. Our conditional bounds are uniform, so only $`o_{\mathbb P}(n)`$ middle steps miss their raw targets, by expectation and Markov. In the critical case all other increments are nonnegative. In the dense case use the following uniform control. For any small fixed $`\delta>0`$, with probability tending to one, for every permutation and every set of at most $`\delta n`$ steps,

```math
\sum_{\rm steps} (R_*-kp^2)\ge -C_1\sqrt\delta\, D
```


with an absolute constant $`C_1`$. For fixed choices the sum is a centered binomial with at most $`\delta n^2`$ trials of probability $`p^2`$. Bernstein and a union bound over $`n!2^n`$ choices prove this, since $`D\gg H`$ and $`v\ge p/2`$. Take $`\delta=3\gamma`$ for the discarded end steps and the failures. The total difference between centering by $`Np^2`$ and using $`S_\pi`$ is $`o_{\mathbb P}(D)`$.

Sum the middle-step bounds, pass to Riemann integrals, and let $`\epsilon,\tau,\gamma`$ decrease to zero. This proves both lower bounds.
