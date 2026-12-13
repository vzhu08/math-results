# Rounding one level of the tree

**Vincent Zhu (research direction) and OpenAI Codex (construction and proof)** · v1 · 13 December 2026

For [the construction](CONSTRUCTION.md) we need concentration of sums of target indicators on the same side of a bipartite graph. Here is the version we use, with proof. The alternating moves are the dependent rounding method of [Gandhi, Khuller, Parthasarathy and Srinivasan](https://www.cs.umd.edu/~srin/PDF/2005/depround-dec05.pdf).

Suppose a finite nonnegative matrix has rows summing to two and column sums $`x_t\le1`$. Then we can randomly select two different supported entries in each row, using each column at most once, with indicators $`I_t`$ of the used columns satisfying

```math
          \mathbb E I_t=x_t,\qquad
          \mathbb E\prod_{t\in F} I_t\le \prod_{t\in F}x_t
 \tag{9}
```

for every set of columns $`F`$.

Take the bipartite graph of entries strictly between zero and one. Along any simple cycle perturb the entries with alternating signs. If there is no cycle but some fractional entry remains, take a simple path between two leaves of a nontrivial tree component. A leaf must be a column, since row sums are integral. Its column sum is strictly between zero and one. Again perturb with alternating signs. In either case all internal sums stay fixed and any two endpoint sums move oppositely.

In each direction move as far as possible while all entries stay in $`[0,1]`$. The endpoint columns each have just one fractional entry and no positive integral one, so their sums also stay in range. Choose probabilities on the two endpoints of this perturbation interval to keep the mean perturbation zero. This freezes at least one additional entry at every step. Column sums have unchanged conditional means. Any product of distinct column sums has nonincreasing conditional mean, since as a function of the perturbation it is constant, affine or a concave quadratic. Iteration proves (9).

Suppose $`0\le w_t\le B`$ with $`B>0`$, $`X=\sum_t w_t I_t`$ and $`m=\sum_t w_t x_t`$. For $`\lambda>0`$ expanding the product with nonnegative coefficients gives

```math
 \mathbb E e^{\lambda X/B}\le
 \prod_t(1+x_t(e^{\lambda w_t/B}-1))
                 \le \exp((e^\lambda-1)m/B).
 \tag{10}
```

The last inequality uses convexity on $`[0,1]`$. Thus for $`x>m>0`$,

```math
                 \Pr(X\ge x)\le
       \exp(-(x\log(x/m)-x+m)/B).
 \tag{11}
```

Use $`\lambda=\log(x/m)`$. For $`m=0`$ the sum is zero almost surely. We will also use

```math
        \Pr\{\sqrt X>\sqrt m+C\sqrt{nB}\}\le e^{-C^2n}
 \tag{12}
```

for $`C>0`$. Indeed $`x\log(x/m)-x+m\ge(\sqrt x-\sqrt m)^2`$ by $`t\log t-t+1\ge0`$ at $`t=\sqrt{x/m}`$. All these bounds hold conditional on the input matrix, even if it was constructed at earlier random steps.
