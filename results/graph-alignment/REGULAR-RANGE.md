# Random regular alignment across growing degrees

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 6 · Proposed proof

Consider independent uniform simple $`d`$-regular graphs on $`n`$ labeled vertices, with $`nd`$ even. Write $`M`$ for their maximum common edge count over vertex bijections, $`p=d/(n-1)`$, $`N=\binom n2`$, $`v=p(1-p)`$, $`L=\log n`$ and $`H=nL`$. We take $`d\le(n-1)/2`$. For larger degrees apply the same statements to both complements. The centered score is unchanged, and the chance term changes from $`Np^2`$ to $`N(1-p)^2`$.

The [slow-degree theorem](REGULAR.md), combined with a coupling, answers the growing-degree question of [D'Ascenzo and Michielan, Section 7](https://arxiv.org/pdf/2610.41735v1#page=27) in the following form. All displayed equivalents are in probability.

## Statements

1. If $`d\to\infty`$ and $`d^2/n=o(L)`$, a single randomized polynomial-time algorithm gives overlap $`Z`$ with

```math
Z-n\ \sim\ M-n\ \sim\ \frac{2n\log d}{\log(nL/d^2)} .
```

For just the leading value of $`M`$ the [deterministic near-quadratic algorithm](ALGORITHM.md) suffices throughout this range, attaining $`(1+o_{\mathbb P}(1))nL/\log(nL/d^2)`$. The stronger surplus statement matters when $`\log d=o(L)`$.
2. If $`d^2/(nL)\to\lambda\in(0,\infty)`$, then $`M/H\to t_1`$, where $`a=\lambda/2`$ and $`t_b`$ solves $`I(t_b)=b`$ on $`t\ge a`$ for $`I(t)=t\log(t/a)-t+a`$.
3. If $`d^2/(nL)\to\infty`$, then

```math
M-Np^2\ \sim\ v\sqrt{2NH}.
```

This includes constant edge density. In this regime take $`I(t)=t^2`$ and $`t_b=\sqrt b`$ on $`t\ge0`$.

In statements 2 and 3 let $`W_\pi`$ denote the overlap for a permutation divided by $`H`$, or its excess over $`Np^2`$ divided by $`v\sqrt{2NH}`$, respectively. For fixed $`t`$ on the indicated branch with $`0<I(t)<1`$,

```math
H^{-1}\log\#\{\pi: W_\pi\ge t\}\ \longrightarrow\ 1-I(t).
```

The last two statements concern the optimum without computational restrictions.

## Coupling and sparse algorithms

For $`d\gg\log n`$, use [Behague, Il'kovič and Montgomery, Theorem 1.1](https://arxiv.org/pdf/2510.20765v2#page=2) on each input independently. With probability tending to one it gives

```math
G^-\subseteq G_d\subseteq G^+,\qquad
G^\pm\sim G(n,p_\pm),\qquad p_\pm\sim d/n .
```

Take a diagonal choice of the error tending to zero, and ensure $`p_-\le p\le p_+`$ by further thinning or enlarging if needed. All uses below are for an analysis of the actual regular inputs. The algorithm needs no access to the coupled graphs.

In the sparse range put $`b=\log(nL/d^2)\to\infty`$. Pass to subsequences with $`\log d/L\to\tau\in[0,1/2]`$.

* If $`\tau=0`$, the first surplus formula is [the slow-degree result](REGULAR.md). For leading order only, the unanchored layer trial of [the near-quadratic method](ALGORITHM.md) gives $`(1-o_{\mathbb P}(1))n`$. Indeed the [large-set property](REGULAR-TOOLS.md) ensures that between consecutive layers any maximal matching leaves fewer than $`\epsilon n`$ vertices per side for every fixed $`\epsilon>0`$. Use a fixed number of layers and then let it increase.
* If $`\tau>0`$, the [independent-bit optimum](README.md) above and below gives $`M\sim nL/b`$, since $`\log(L/(np_\pm^2))=b+o(1)`$. As $`L-b=2\log d-\log L\sim2\log d`$, subtraction of $`n`$ gives the formula for the surplus.

We must check the algorithm in the second case because the output of a greedy procedure need not be monotone. For $`\tau=1/2`$ the single-pair trial uses the uniform availability property of $`G^-`$ at the lower weight threshold in [the upper-boundary proof](README.md). Existence of a qualifying pair in **every** two large subsets persists under adding edges. Hence processing the actual weights in descending order gives the same lower guarantee. The number of counter increments is at most $`nd^2=o(n^2L)`$ deterministically. The setup, bucket scan and scoring add $`O(n^2)`$ work.

For $`0<\tau<1/2`$ use the path trial at any fixed anchor fraction $`1/h_0`$ and fixed length parameter $`t`$. Here $`h_0,t\ge2`$ are integers. Write $`\alpha_\pm=-\log p_\pm/L`$, $`\beta_\pm=2\alpha_\pm-1`$ and $`B`$ for the slowly growing integer of [the implementation analysis](ALGORITHM.md). Use the counts $`R_i=\lceil ix\rceil`$ for

```math
x=1/\beta_+-1-\frac{\log B}{tL}.
```

These occur in the finite menu for large $`n`$. Since both exponents stay inside the interior range,

```math
0\le \frac{1}{\beta_+}-\frac{1}{\beta_-}
=\frac{2\log(p_+/p_-)}{L\beta_+\beta_-}=o(1/L).
```

Thus $`x\le 1/\beta_- -1-(\log B)/(2tL)`$ eventually. The uniform Janson estimate in [the interior proof](README.md) at $`p_-`$ uses this upper bound in the shared-edge estimate. Indeed each interval of length $`v_0`$ bears at most $`\lceil v_0x\rceil<v_0x+1`$ leaves, using the original real slope, and the menu replacement preserves every count. When both coincident fresh sets are nonempty, the contribution per pattern is now $`O(n^{-1}B^{-\beta_-/(2t)})=o(1/n)`$. The one-sided estimate is unchanged. Thus every collection of large fresh subsets still supports a path on the actual graph pair. Conversely, marking products and the number of all witness prefixes followed by another pair of edges are bounded by the counts at $`p_+`$. The prefix estimate there gives at most $`n^2 B`$ in expectation per transition layer, so the $`n^2B^2`$ cap works with high probability. Therefore the same deterministic trials attain the lower bound. Taking the better of this algorithm and the polynomial [anchor-cycle algorithm](REGULAR.md) proves statement 1 by the subsequence argument.

## Critical window

The two independent binomial pairs in the sandwich, one at each density, are each in the same critical window. Here independence is between the two inputs at any given density. The upper and lower graphs within one coupling need not be independent. For raw overlaps the maximum and the count exceeding a given threshold are both monotone. Apply [the critical-window theorem](THRESHOLD.md) at each density. This proves statement 2 including the count.

## Dense case, transferring every centered score at once

A relative $`o(1)`$ change in edge probability may change the mean overlap by more than the scale we seek. We bound the effect of the discrepancy against an independent centered input instead.

First note the elementary conditioning cost

```math
\Pr(G(n,p)\ \text{is }d\text{-regular})\ge\frac{1}{(N+1)n^n}.
```

The binomial edge count has a mode at $`nd/2`$, its integer mean. Among graphs with that count, the all-equal degree vector maximizes the number of realizations. Indeed if two target degrees differ by at least two, transfer one unit from the larger to the smaller. Fix the induced graph on all other vertices and whether the edge between these two is present. For every outside vertex the number of required incidences to this pair is then fixed. The vertices needing exactly one give a binomial coefficient for the number of choices. Balancing the target degrees moves the coefficient toward its center, and the other contributions to both degrees are equal. Summing and iterating proves the assertion. There are at most $`n^n`$ degree vectors. Conditional on the regular event the distribution is uniform.

Use centered vectors $`X,Y`$ for the regular pair and $`X^-,Y^-`$ for the lower binomial pair, each centered by its own marginal probability. With probability tending to one,

```math
\|X-X^-\|_2^2=o(Np),\qquad \|Y-Y^-\|_2^2=o(Np).
```

Indeed on inclusion the number of differing coordinates is the difference between $`nd/2`$ and the binomial edge count, which is $`o_{\mathbb P}(Np)`$, and the change of centering costs $`N(p-p_-)^2=o(Np)`$. The little-oh bounds may be taken deterministic on events of probability tending to one.

For any deterministic coefficients $`|w_e|\le2`$ with $`\sum w_e^2\le\delta_n Np`$, $`\delta_n\to0`$, consider the sum against the permuted centered bits of an independent graph at density $`p`$ or $`p_-`$. For independent bits the variance is $`O(\delta_n Np^2)`$ and Bernstein's inequality at any fixed positive multiple of $`D=v\sqrt{2NH}`$ gives probability $`\exp(-\omega(H))`$, since $`D^2\gtrsim Np^2 H`$ and $`D/H\to\infty`$. This bound survives both conditioning at $`p`$ on regularity and a union bound over $`n!`$ permutations.

Write $`Y_\pi`$ for the permuted vector, and similarly for the other inputs. The difference of the two centered scores is

```math
\langle X-X^-,Y_\pi\rangle+
\langle X^-,(Y-Y^-)_\pi\rangle.
```

Condition in the first term only on the first coupling, and in the second only on the second coupling, reversing the permutation there. The preceding estimate makes the supremum of the absolute difference $`o_{\mathbb P}(D)`$. Because each regular graph has exactly $`Np`$ edges, its pair's centered score equals its raw overlap minus $`Np^2`$. The lower binomial normalization differs by a factor $`1+o(1)`$. The [dense theorem](THRESHOLD.md) now transfers the maximum and, by comparing thresholds $`t\pm\epsilon`$ then taking $`\epsilon`$ to zero, the exponential count. This proves statement 3.
