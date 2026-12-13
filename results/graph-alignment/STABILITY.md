# Agreement and instability of nearly optimal matchings

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics)

13 December 2026 · Graph alignment, version 2 · Proposed proof

Use $`W_\pi,t_1,H,N`$ from [the optimum theorem](THRESHOLD.md). Take either its critical regime or its dense regime with $`p\le1/2`$. Compare inputs $`(X,Y)`$ and $`(X',Y)`$, where the pairs $`(X_e,X'_e)`$ are independent across edges, independent of $`Y`$, with Bernoulli $`p`$ marginals. Permutations agree on the fraction $`q=n^{-1}|\{i:\pi(i)=\rho(i)\}|`$ of vertices. All scores below are on their respective inputs.

## Three conclusions

1. Fix $`0<\gamma<1/2`$. For some $`\epsilon>0`$, with probability $`1-\exp(-\Omega(H))`$ no two permutations of scores at least $`t_1-\epsilon`$ have $`q\in[\gamma,1-\gamma]`$. The constants are uniform in the couplings, which may include identical inputs.
2. Suppose $`X'`$ is made by independently resampling each bit of $`X`$ from its original marginal with fixed probability $`\xi>0`$. For every $`\gamma>0`$ there exists $`\epsilon>0`$ such that with the same high probability **every** pair at level $`t_1-\epsilon`$ has $`q<\gamma`$. Thus even the best choice between ties cannot preserve a positive fraction of the images at asymptotically optimal scores.
3. There are constants $`\epsilon,c>0`$ such that any deterministic rule whose output permutation always changes in at most $`n/4`$ positions when one bit of $`X`$ is flipped has

```math
\Pr(W_{\rm output}<t_1-\epsilon)\ \ge\ \frac{c}{Np}.
```

This remains true with a shared random seed independent of the graphs if the single-bit condition holds for each seed. The condition may also fail at input-seed pairs of probability $`o(1/(Np))`$, with failure defined as existence of a bad flip at that pair.

These are restrictions on stability. They do not exclude general polynomial-time algorithms. [Du, Gong and Huang, v2, Theorem 4.1 and §4.1](https://arxiv.org/pdf/2307.06590v2#page=32) prove a dense overlap gap and use single-edge interpolation to obstruct high success probability for stable rules. We use this idea with the critical truncation, give a perturbation conclusion and count only actual flips along the interpolation.

## Intermediate agreement

The number of permutation pairs with agreement $`q`$ is at most $`\exp((2-q)H+O(n))`$ by the factorial estimate in [the second moment argument](THRESHOLD.md). In the dense case the joint bound there at level $`t_1=1`$ beats this entropy because

```math
\frac{2}{1+q^2}-(2-q)=\frac{q(1-q)^2}{1+q^2}>0.
```


It still does so uniformly on the given compact interval if the level is decreased by a sufficiently small constant.

In the critical case write $`t=t_1`$. For any fixed $`d>0`$, except with probability $`\exp(-\Omega_d(H))`$, all permutations of score at least $`t-\epsilon`$ on either input have at most $`(t(|A|/n)^2+d)H`$ overlapping edges on each vertex set $`A`$, for sufficiently small fixed $`\epsilon>0`$. Indeed, first exclude all scores above $`t+d/2`$ by the binomial bound and union bound. Conditional on any one total between the two levels the hypergeometric estimate gives failure probability at most $`2^n\exp(-c_d H)`$ for that permutation. The probability of reaching the lower level itself is at most $`\exp(-I(t-\epsilon)H+o(H))`$. Choose $`1-I(t-\epsilon)<c_d/2`$ before summing over permutations.

For two high scores satisfying these caps, the trimmed sum of [the critical pair proof](THRESHOLD.md) is at least $`((2-q^2)t-2\epsilon-d)H-O(n)`$. At $`\theta=\log(t/a)`$ that proof gives a probability upper bound with exponent

```math
[-(2-q^2)+\theta(2\epsilon+d)+o(1)]H.
```


Now $`2-q^2-(2-q)=q(1-q)`$ is bounded below on the interval in question. Take $`d`$ small and then $`\epsilon`$ small. A union bound proves the first conclusion.

## Agreement close to one

For resampling with probability $`\xi`$, the improved dense pair bound uses denominator $`1+(1-\xi)q^2`$. At $`q=1`$ the cost $`2/(2-\xi)`$ strictly exceeds one. This excludes all $`q`$ sufficiently close to one at a sufficiently high level.

For critical inputs use the untrimmed exponential moment at $`\theta/2`$ on each score. Conditional on $`Y`$ its factors are $`K(Y_{\pi e},Y_{\rho e})`$ with

```math
K(u,w)=\mathbb E \exp\big(\tfrac{\theta}{2}(X_e u+X'_e w)\big).
```


The kernel is positive semidefinite, being a mixture with weights $`1-\xi,\xi`$ of a Gram kernel (same bit) and a rank-one kernel (independent bits). Hence each factor is at most the geometric mean of the two diagonal values. Both permutations use each edge exactly once, so the unconditional joint moment is at most $`(\mathbb E K(Y_e,Y_e))^N`$. With $`z=e^{\theta/2}-1`$ the single factor is exactly

```math
1+p^2\big(e^\theta-1-\xi(1-p)z^2\big).
```


This gives exponent at most $`[-1-a\xi z^2+\theta\epsilon+o(1)]H`$ for two scores of at least $`t-\epsilon`$. This beats the pair count near $`q=1`$. Apply the first conclusion on the remaining compact interval to prove the second, reducing $`\gamma`$ if necessary.

## Single-edge interpolation

Use the first conclusion with $`\gamma=1/4`$ and the second at $`\xi=1`$ with the same $`\gamma`$. Take the smaller of their two tolerances. Resample all $`N`$ bits in a uniform random order from fresh independent bits. There are only $`N+1`$ comparisons of the starting instance with the successive states. Conditional on the order, each comparison has an allowed coupling. With probability tending to one, all the intermediate gaps hold and the final agreement of high-scoring permutations is less than $`1/4`$.

Suppose all states have high scores and the stability condition holds. The output starts at agreement one with itself and ends below $`1/4`$. Actual changes have size at most $`1/4`$ in agreement fraction, so it must visit the forbidden interval. Thus with high probability the initial state is bad, or some actual flip has a bad endpoint. A state is bad if it has low score or violates stability.

Let $`b`$ be its probability under the original law. At any fixed step, conditional on the resampling order, the pre-state and post-state each have that law. Hence the selected index is uniform and independent of either one state separately. Given the pre-state, the probability of an actual flip is at most $`p+|E(X_{\rm current})|/N`$, where $`|E(X_{\rm current})|`$ denotes the number of present edges. The same holds backward, as the replaced bit is independent of the post-state. The seed can be included in the conditioning. Thus a specified endpoint is bad and the bit changes with probability at most $`3pb+\exp(-\Omega(Np))`$, using the binomial upper tail above $`2Np`$. It follows that

```math
1-o(1)\le b+6Npb+2N\exp(-\Omega(Np)).
```


Subtracting the allowed exceptional probability for stability proves the last conclusion.
