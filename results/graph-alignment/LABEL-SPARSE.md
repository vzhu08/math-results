# Sparse alignment from paired lists

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 5 · Proposed proof

Use the [paired model](DENSE.md). Two independent $`G(n,p)`$ graphs are processed separately. For each of $`M`$ indices, two prescribed local rules supply labelings, one from each input. We can select the best **common index** after seeing the outputs. The rules can be different on the two sides and every rule can be required to be canonical. There are no computation bounds.

Suppose $`p=n^{-\alpha+o(1)}`$, $`1/2<\alpha<1`$ fixed. Write $`\beta=2\alpha-1`$, $`h=\log(n!)`$, $`L=\log n`$, $`c_n=(\log M)/h`$. Then the optimum expected overlap is

```math
n\left(\min\left\{\frac1\beta,\frac1\alpha+\frac{c_n}{\beta}\right\}+o(1)\right).
```

The gain $`V`$ over chance has the same expression since $`Np^2=o(n)`$. The first-order optimum with **both** inputs visible becomes attainable at rate $`y=1/\alpha-1`$. For instance, at $`\alpha=3/4`$ one comparison gives $`4n/3`$ to first order, and $`(n!)^{1/3+o(1)}`$ comparisons suffice for $`2n`$.

This also bounds any Cartesian list from above using its total number of comparisons. Attainment here uses coordinated pairs of rules. The argument does not assert the same value for every prescribed Cartesian split.

## Upper bound

Use the product inequality method of [the dense case](DENSE.md) on **uncentered** bits. Write $`\alpha_n=-\log p/L`$, $`d=2\alpha_n`$, and

```math
a=(2\alpha_n-1)L-C
```

for a sufficiently large absolute constant $`C`$. For large $`n`$, $`1<d<2`$ is bounded away from both endpoints. For a nonnegative function on a Bernoulli $`p`$ bit $`U`$ with $`\|f\|_d=1`$,

```math
(\mathbb E f)^2+(e^a-1)p^2 f(1)^2\le1+O_\alpha(e^ap^2).
```

Indeed this is immediate if $`f(1)^{d-1}\le2d`$. Otherwise, writing $`w=f(1)`$ and using concavity,

```math
\mathbb E f\le (1-pw^d)^{1/d}+pw\le1-pw^d/(2d).
```

Also $`w\le p^{-1/d}`$, so $`e^apw^{2-d}\le e^ap^{2-2/d}=e^{-C}\le1/(2d)`$. This proves the inequality.

By Cauchy–Schwarz applied to the two components and homogeneity, for independent $`U,W`$ the kernel $`e^{aUW}`$ satisfies

```math
\mathbb E f(U)g(W)e^{aUW}\le (1+O_\alpha(e^ap^2))\|f\|_d\|g\|_d.
```

Tensorize, use output densities at most $`e^h`$, and sum exponentials as before. Since $`Ne^ap^2=O(n)`$, the expected best overlap is at most

```math
\frac{\log M+2(1-1/d)h+O_\alpha(n)}{a}.
```

This gives the claimed affine bound for bounded $`c_n`$. For any list use also the [unrestricted upper bound](README.md), which holds in expectation by its exponentially small upper tail and the deterministic bound $`N`$.

## Two nested anchor patterns

[The single-rule construction](DENSE.md) already gives the rate-zero endpoint. To attain the other endpoint we will guess part of a joint witness. We need two compatible spacings of the leaves on the same tree.

Choose irrational numbers $`0<z<y`$ and $`z<x<1/\beta-1`$. Put $`A_t=\lceil tx\rceil`$, $`B_t=\lceil tz\rceil`$. For every $`t\ge1`$ there is a rooted tree with $`t`$ ordinary vertices bearing $`A_t`$ additional leaves, of which $`B_t`$ are red. At each ordinary vertex the entire descendant subtree, including that vertex, has exactly $`A_s`$ leaves and $`B_s`$ red leaves if it contains $`s`$ ordinary vertices.

To prove this, the one-vertex case is immediate. For $`t=m+1`$ use a child subtree of size $`m`$ and place the incremental leaves at the root whenever $`A_{m+1}-A_m\ge B_{m+1}-B_m`$. As $`z<1`$, the only obstruction is increments zero and one, respectively. Then $`x<1`$ and

```math
\{mx\}<1-x<1-z<\{mz\},
```

where braces denote fractional part. Thus $`\lfloor mx\rfloor>\lfloor mz\rfloor`$. Among $`1\le i<m`$, exactly $`\lfloor mx\rfloor`$ indices satisfy $`\{ix\}\ge1-x`$, by counting unit jumps of the floor. The corresponding count for $`z`$ is smaller. Pick an index satisfying this condition for $`x`$ alone. Then $`\{ix\}>\{mx\}`$ and $`\{iz\}<\{mz\}`$, so

```math
A_i+A_{m-i}=A_m=A_{m+1},\qquad
B_i+B_{m-i}=B_m+1=B_{m+1}.
```

Use both subtrees as children and give the new root no leaves. This proves the construction.

Consequently every connected set of $`u`$ ordinary vertices bears strictly fewer than $`xu+1`$ leaves and $`zu+1`$ red leaves. Start with the subtree at its top vertex and subtract the disjoint removed descendant subtrees, each of which has at least its linear quota of each kind. Including the $`u-1`$ internal edges, the two edge counts are below $`(1+x)u`$ and $`(1+z)u`$ respectively. Sum over components to cover arbitrary sets.

## Joint witnesses and their projections

Fix $`t`$ large and a small constant anchor fraction $`\delta>0`$. Identify these anchors by the identity between graphs. Split them into $`A_t`$ pools of comparable sizes, one per leaf. In each graph divide the other vertices into $`t`$ equal fresh pools, one per ordinary vertex, ignoring bounded leftovers. A full witness chooses one vertex per fresh pool on each side and a shared anchor in each leaf pool. Require the ordinary tree and all leaf edges in both graphs.

With high probability we can pack $`\lfloor (1-\delta-\epsilon)n/t\rfloor`$ such witnesses, with no reuse of fresh vertices, for any fixed small $`\epsilon>0`$. Here is the [uniform Janson argument](README.md) in this setting. In every pair of collections of fresh subsets of sizes at least $`\epsilon n/(2t)`$, count candidate witnesses. For a pair with coincident fresh sets $`S,T`$ in the two graphs, $`b`$ coincident leaves and $`e_1,e_2`$ shared required edges, its coincidence pattern contributes at most

```math
O(1)n^{-|S|-|T|-b+\alpha_n(e_1+e_2)}
```

to the normalized dependency sum, including the diagonal. Pool labels separate all positions. For $`S\ne\varnothing`$ we have $`e_1\le |S|-1+b`$ and $`e_1\le(1+x)|S|`$. Hence

```math
2|S|+b-2\alpha_n e_1\ge1+(1-(2\alpha_n-1)(1+x))|S|.
```

The last coefficient stays positive. Average with the analogous inequality when both sets are nonempty. If only $`S`$ is nonempty, $`e_1\ge1`$ is required for dependence and $`|S|+b-\alpha_n e_1\ge1+(1-\alpha_n)e_1`$. There are boundedly many patterns, so the normalized sum is $`O(n^{-1-\xi})`$ for fixed $`\xi>0`$. Janson and a union bound over at most $`4^n`$ choices prove availability. Greedy removal now proves the packing claim.

On **one** side fix any tuple of red anchor labels. A red embedding consists of one fresh choice per ordinary vertex with the tree edges and all red leaf edges present. With high probability, simultaneously for all red tuples on both sides, the number of such embeddings is at most

```math
n^{\gamma_n+\epsilon},\qquad \gamma_n=t-\alpha_n(t-1+B_t).
```

Indeed for a fixed tuple, bound the $`\ell`$th moment for any fixed positive integer $`\ell`$ by exposing the choices of $`\ell`$ embeddings successively in the moment expansion. If positions $`U`$ reuse fresh vertices of previous embeddings, these positions have at most $`\ell^{|U|}`$ choices and at most $`(1+z)|U|`$ required edges can be saved. The total extension factor for that pattern, counting choices times probabilities of newly required edges, is at most

```math
O_\ell(1)n^{\gamma_n-|U|+\alpha_n(1+z)|U|}\le O_\ell(1)n^{\gamma_n}
```

since $`\alpha(1+z)<1`$. This works even for identical embeddings. The moment is $`O_{\ell,t}(n^{\ell\gamma_n})`$. Take $`\ell\epsilon>B_t+1`$ in Markov's inequality and sum over tuples. This bound on counts needs no conditioning on the greedy packing.

## Turning witnesses into a list

Use as many ordered blocks as in the packing claim, one for each witness. For each list index and block, in advance independently choose a shared uniform tuple of red anchor labels. On each side separately pick a uniform red embedding for that tuple, independently over sides and blocks from the entire local graph. If there is no choice or a fresh vertex is reused, that side may return any labeling. Otherwise put those fresh vertices in the corresponding output block in tree order, keep all anchor labels, and complete the labeling arbitrarily.

Condition on a typical input pair satisfying both preceding estimates and fix one ordered full packing. In one block the probability of guessing its red tuple and exactly its two projected embeddings is at least

```math
n^{-B_t-2\gamma_n-2\epsilon}.
```

All these events are independent over blocks given the inputs and the chosen witnesses. If all occur the full packing is aligned, including the other leaves, whether or not the local rules detect them. The overlap is at least

```math
\lfloor (1-\delta-\epsilon)n/t\rfloor(t-1+A_t).
```


As $`z`$ increases to $`y`$, $`x`$ increases to $`1/\beta-1`$ and $`t`$ increases, the cost per vertex $`(B_t+2\gamma_n+2\epsilon)/t`$ approaches $`y`$ in the iterated limit, because $`1-\alpha(1+y)=0`$. The gain per packed vertex approaches $`1/\beta`$. Thus for any fixed rate strictly greater than $`y`$ and any desired accuracy, choose fixed parameters so that $`\exp(c h)`$ independent indices hit a full witness with probability tending to one at that accuracy. Indeed $`h\sim nL`$ and the product of list size and the single-index success lower bound tends to infinity exponentially in $`h`$. Average over the advance choices and use [the canonical table argument](DENSE.md) for private randomness.

Finally, along any subsequence with $`c_n\to c>0`$ (possibly infinite), choose $`0<\lambda<\min(1,c/y)`$. Use the high-rate procedure on $`\lfloor\lambda n\rfloor`$ vertices with a fixed rate above $`y`$ and below $`c/\lambda`$. This fits since the log factorial of that order is asymptotic to $`\lambda h`$. On the remaining vertices use the same single rule at every index. Each induced subgraph has the same limiting exponent $`\alpha`$, and cross edges can be ignored. Apply the canonical table argument to the whole input. The limiting lower coefficient is at least $`\lambda/\beta+(1-\lambda)/\alpha`$. Let $`\lambda`$ approach its upper endpoint and use $`y/\beta=1/\beta-1/\alpha`$. This proves the formula, including at $`c=y`$.
