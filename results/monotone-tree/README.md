# Monotone binary trees in the hypercube

**Vincent Zhu (research direction) and OpenAI Codex (mathematical construction and writing)**

v2 · 13 December 2026 · Proposed proof for review

**Novelty.** We believe the eventual bound within one dimension of the counting bound for both embedding conventions is new. [Comparison with prior work, 13 December 2026](../../PRIOR-WORK.md#monotone-binary-trees)

[Prefix weights](PREFIX.md) · [Rounding](ROUNDING.md) · [Construction](CONSTRUCTION.md) · [Exact dimensions through depth 20](FINITE.md) · [Lean scope](VERIFICATION.md)

## The problem

Write $`T_d`$ for the binary strings of lengths $`0`$ through $`d`$, with edges from each string of length less than $`d`$ to its two one-bit extensions. Let $`m(d)`$ be the least $`n`$ for which there is an injection into subsets of $`[n]`$ that strictly increases by inclusion on every edge. Incomparable vertices may have comparable images. Let $`m_1(d)`$ ask in addition that the root have empty image and every edge add exactly one element. In the one-element version we can always subtract the root image, so the extra root convention is harmless.

[Dömötör Pálvölgyi's question on MathOverflow](https://mathoverflow.net/questions/168099) (2014, edited 26 January 2015) asks for the dimension and suggests a leading coefficient of about $`1.29`$ and an answer within one of the obvious counting bound. See also [Pálvölgyi, *Weak embeddings of posets to the Boolean lattice*, p. 2](https://arxiv.org/pdf/1606.08226v4#page=2). We address the embedding question directly.

**Earlier results.** The one-bit problem has also been called oriented embedding. [Sergej L. Bezrukov (1994)](https://doi.org/10.1017/S0963548300000948) improved Ivan Havel's 1982 upper bound of 3/2 to 4/3 plus a vanishing error for dimension divided by the number of levels. Counting the root adds one level to the depth and leaves the limiting ratio unchanged. The proposed result here gives the smaller limiting coefficient 1.293815... and a bounded difference from the leaf count. [Earlier finite results](FINITE.md) include an exact depth-seven proof.

Define

```math
 V(n,d)=\sum_{j=d}^n\binom nj,\qquad V_1(n,d)=\binom nd .
```

Let $`b(d)`$ be the least $`n`$ with $`V(n,d)\ge 2^d`$. Each leaf needs a distinct set of size at least $`d`$, so $`b(d)\le m(d)`$.

**Theorem.** For all sufficiently large $`d`$,

```math
              b(d)\le m(d)\le m_1(d)\le b(d)+1.
 \tag{1}
```

Both $`m(d)=b(d)`$ and $`m(d)=b(d)+1`$ occur infinitely often. There are also infinitely many depths with $`m(d)<m_1(d)`$.

More precisely, let $`p`$ be the unique solution in $`(1/2,1)`$ of

```math
 -p\log p-(1-p)\log(1-p)=p\log 2,
```

and put

```math
 q=1-p,\qquad \tau=1-(q/p)^2,\qquad K=p/(2p-1).
```

All logs are natural. Numerically, $`1/p=1.29381537\ldots`$ and $`\tau=0.91367252\ldots`$.

**Capacity assertion.** Along any sequence with $`n\to\infty`$ and $`d/n\to p`$, take $`D=V`$ for the unrestricted problem or $`D=V_1`$ for the one-element problem.

* Existence of the respective embeddings implies $`2^d/D(n,d)\le\tau+o(1)`$.
* For each fixed $`\epsilon>0`$, if $`2^d/D(n,d)\le\tau-\epsilon`$, the respective embeddings exist for all sufficiently large indices in the sequence. In the unrestricted case we can add just one element at every step except possibly the last.

The statement leaves a shrinking transition region. We do not settle the one-bit bound for every small depth or give an exact criterion inside that region.

## Why a fraction of the cube is unavailable

Give the $`n`$ coordinates independent Bernoulli states of parameter $`z\in(0,1)`$. Label each tree edge by any one element added along it. No path repeats a label. A set containing the image of a vertex at depth at least $`l`$ contains all labels of some path of length $`l`$ starting at the root.

Let $`s_0(z)=1`$ and

```math
                  s_{l+1}(z)=1-(1-z s_l(z))^2 .
```

The probability that some such path uses only coordinates in state one is at most $`s_l(z)`$. In fact either initial edge uses a bit absent from its own descendant tree. Inductively the probability of success through that branch is at most $`z s_{l-1}(z)`$. The two failure events are decreasing and positively correlated. For completeness, condition on one bit and use induction on the other bits for the conditional covariance. The covariance of the conditional means is $`z(1-z)`$ times a product of two differences of like sign, hence nonnegative. Multiplying the two failure bounds proves the assertion.

For fixed $`l`$ and $`j=d+O(1)`$, the proportion of $`j`$-sets containing a successful path is at most $`s_l(p)+o(1)`$. Indeed take $`z=p+\eta<1`$ with fixed $`\eta>0`$. With probability tending to one the Bernoulli set has size at least $`j`$. The successful proportion is nondecreasing in the set size by sampling initial segments of a uniform permutation. Now let $`\eta`$ decrease to zero. In the unrestricted case we can sum over fixed offsets because successive binomial coefficients from rank $`d`$ onwards have ratios bounded by a fixed number less than one. Finally $`s_l(p)`$ decreases to the larger solution of $`s=1-(1-ps)^2`$, namely $`\tau`$. This proves necessity.

In the opposite direction the [first few levels](PREFIX.md) are built so that the proportion from this argument is nearly attainable. We reweight extensions in favor of sets accessible through few different branches. [Dependent rounding](ROUNDING.md) builds the actual tree. The main difficulty at the last ranks is that some sets can receive more than unit fractional load. In [the construction](CONSTRUCTION.md) we show that each parent has very few such neighbors. This lets us discard the overloaded targets before rounding.

## Rounding the dimension

Set

```math
 x_d=\frac d p+\frac{\frac12\log(2\pi q d)-\log K}{\log(1/q)},\qquad
 u=\frac{\log(1/\tau)}{\log(1/q)},\qquad
 v=\frac{\log(K/\tau)}{\log(1/q)} .
```

Then

```math
 \begin{aligned}
 b(d)&=\lceil x_d+o(1)\rceil,\\
 m(d)&=\lceil x_d+u+o(1)\rceil,\\
 m_1(d)&=\lceil x_d+v+o(1)\rceil .
 \end{aligned}
 \tag{2}
```

Here each line allows its own error tending to zero **inside** the ceiling. Indeed if $`n=x_d+O(1)`$, Stirling's formula gives

```math
 \log\binom nd=d\log2+(n-d/p)\log(1/q)
                      -\tfrac12\log(2\pi q d)+o(1).
```

This follows by expanding the entropy term as a function of $`n`$ at fixed $`d`$. There the first derivative is $`\log(1/q)`$ and the second derivative in this range is $`O(1/d)`$. Also $`V(n,d)/V_1(n,d)\to K`$ by the geometric ratios above. Thus for any fixed $`\eta>0`$, integers within a bounded distance of the respective centers, but at least $`\eta`$ below or above, fail or succeed respectively. This uses the two capacity implications and, for $`b(d)`$, its definition. Monotonicity in $`n`$ yields (2).

We have $`0<u<v<1`$ (about $`0.061`$ and $`0.296`$), so (2) gives (1). The fractional parts of $`x_d`$ are dense even after any finite initial segment is removed. For rational $`1/p`$ restrict to a suitable arithmetic progression and use the unbounded logarithmic term with increments tending to zero. For irrational $`1/p`$ take arbitrarily fine finite nets from initial multiples modulo one. Translated to any sufficiently late block of that fixed length the logarithm changes by $`o(1)`$, so the perturbed block is still a net with arbitrarily small mesh. Applying (2) on closed subintervals of $`(0,1-v)`$, $`(1-v,1-u)`$ and $`(1-u,1)`$ proves all the infinite-occurrence statements.

The dimension and capacity theorems are written proofs. A separate AI review supported the argument, including the estimates for the last levels. The literature comparison is limited to the embedding question. We make no priority claim.
