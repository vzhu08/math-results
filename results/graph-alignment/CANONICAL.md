# How much does separate canonical labeling lose?

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 7 · Proposed proof

[Mathias on MathOverflow](https://mathoverflow.net/questions/221066) asks about expected edit distance versus distance after canonical labeling, specifically for Nauty. The question does not specify the graph law. We take graph edit distance up to vertex relabeling, with unit cost for each edge insertion or deletion. The matrix distance uses half the **entrywise** $`\ell^1`$ difference of symmetric adjacency matrices. Other norms need not count unordered edges. A canonical rule $`C`$ chooses one labeled representative of each isomorphism class.

There is a law-independent identity, and for independent uniform graphs there is a universal leading term that applies to every canonical rule. We also determine the best possible improvement from choosing the rule. No assumption on how Nauty breaks ties is needed. The optimum over rules does not specify the lower-order performance of a particular implementation.

## Any law

**Priority correction, 13 December 2026.** The finite theorem was already proved. On 2 December [Open Math Agents credited @alireza-karimi](https://github.com/lefttosolve2/open-math-agents/commit/83f1bdc3730d172b83cad9b5ce7b45c01c08fb98) with [a Lean solution](https://github.com/lefttosolve2/open-math-agents/blob/83f1bdc3730d172b83cad9b5ce7b45c01c08fb98/proofs/mo-221066.lean#L334-L350). [Musemath posted another proof on 8 December](https://github.com/Allknowingroger/Musemath/blob/6463058e9b8322cbd194755a95239a8c4e1a7ecf/proofs/mo-221066.lean). Our [version 5](https://github.com/vzhu08/math-results/blob/7ddb870be87b72c861a0e3189345ff7e269b112b/results/graph-alignment/LABEL-CHECKS.md) missed both. Our Lean file is an alternative proof. See [the scope comparison](LABEL-CHECKS.md#earlier-proofs-of-the-finite-theorem).

Write $`O(X,Y)`$ for the number of common edges in the displayed labels and $`M`$ for its maximum over relabelings. Each displayed distance is $`|E(X)|+|E(Y)|-2O`$. Hence for **any** joint law,

```math
\mathbb E(d_{\rm matrix}-d_{\rm edit})
=2\mathbb E[M-O(C(X),C(Y))]\ge0.
```


For $`n\ge4`$ even independent draws from a common law can give zero or a strictly positive answer for every rule. A point mass gives zero. For a positive example take four distinct vertices $`a,b,c,d`$ and the following five graphs with all other vertices isolated. Sample uniformly from these five, independently twice.

| Graph | Edges |
|---|---|
| $`A`$ | $`ab,ac`$ |
| $`B`$ | $`ab,ac,ad,bc`$ |
| $`S`$ | $`ab,ac,ad`$ |
| $`T`$ | $`ab,ac,bc`$ |
| $`P`$ | $`ab,ad,bc`$ |

If all distances were optimal, containment up to relabeling would imply literal containment of the canonical edge sets. Indeed the best overlap then equals the smaller edge count. Each of $`S,T,P`$ contains a copy of $`A`$ and lies in $`B`$. They are pairwise nonisomorphic, being a star, a triangle and a path with isolated vertices added. Thus three distinct sets of size three would lie between a fixed two-element set and a fixed four-element set. Only two are possible. At least one unordered pair has a loss of two or more edits, so the expected loss is at least $`4/25`$. This is sharp. Take the five displayed sets as representatives and extend the rule arbitrarily to other classes. Only $`A,P`$ then misses its best overlap, by one edge. In particular any two distinct middle representatives share two edges, which is best possible since they are nonisomorphic. Every full-support independent identically distributed law also has a positive gap. For $`n\le3`$ one can choose nested representatives in increasing order of edge count.

This proves the mathematical content of the [finite formulation of the question](https://lefttosolve.com/p/mo-221066). The remainder studies an asymptotic version.

## Independent random graphs

Let $`X,Y`$ be independent $`G(n,p)`$, and put

```math
N=\binom n2,\quad h=\log(n!),\quad v=p(1-p),\quad
\kappa(p)=\frac{1-2p}{\log((1-p)/p)},\qquad \kappa(1/2)=1/2.
```


Assume $`0<p<1`$. Let $`b_e=\Pr(e\in C(X))-p`$ and $`B(C)=\sum_e b_e^2`$. Since relabeling preserves the number of edges, $`\sum b_e=0`$. Therefore

```math
\mathbb E d_{\rm matrix}=2Nv-2B(C),\qquad
\mathbb E(d_{\rm matrix}-d_{\rm edit})=2(\mathbb E M-Np^2-B(C)).
```


For every rule, even if its output is allowed to depend on the original labels,

```math
0\le B(C)\le \kappa(p)h.
```


For **fixed** $`p`$, uniformly in the choice of $`C`$, [the maximum theorem](THRESHOLD.md) now gives

```math
\mathbb E(d_{\rm matrix}-d_{\rm edit})
=(1+o(1))\,2v\sqrt{2Nh}.
```


In particular at $`p=1/2`$ the expected gap is asymptotic to $`\tfrac12 n^{3/2}\sqrt{\log n}`$. Even the best separate labeling saves only about $`n\log n`$ edits over independent original labels at that density.

Here are sharper statements about what separate labeling can achieve. In each supremum the rule can depend on $`n`$ and the law. There is no computational restriction.

1. If $`p\le1/2`$ and $`\log(1/p)=o(\log n)`$, then $`\sup_C B(C)\sim \kappa(p)h`$. The same applies to complements. The [proof with lists](DENSE.md) also determines the extra improvement from testing several pairs of labelings at fixed $`p`$. A [separate note](LABEL-BOUNDARY.md) treats every list size at exponent $`1/2`$.
2. For $`p=n^{-\alpha+o(1)}`$, fixed $`0<\alpha<1`$, $`\sup_C B(C)\sim n/\alpha`$. If $`1/2<\alpha<1`$ the smallest possible expected gap is consequently

```math
(2+o(1))n\left(\frac1{2\alpha-1}-\frac1\alpha\right).
```

See [the sparse proof](LABEL-SPARSE.md) and [the joint optimum](README.md). The upper tail estimate in the latter gives convergence of the normalized mean too, since the probability of exceeding any fixed factor above the bound is exponentially small in $`n\log n`$ and $`M\le N`$.
3. For $`p=c/n`$, fixed $`c>0`$, a single canonical rule achieves expected gap $`O(n\log\log n/(\log n\log\log\log n))`$. Thus the best separate rule attains the joint optimum to first order at this density.

The first two upper bounds have an entropy proof. The third claim uses the [forest algorithm](RANK.md). Verification and the exact scope of the Lean result are in [the checks](LABEL-CHECKS.md).

## Entropy bound

Let $`P`$ be the product graph law and $`Q`$ the law after relabeling. Then $`Q\le n!P`$ pointwise because all preimages are relabelings of the same output with equal probability. The bound also applies to a randomized rule. By entropy subadditivity, with $`D`$ denoting relative entropy,

```math
\sum_e D(\operatorname{Ber}(p+b_e)\Vert\operatorname{Ber}(p))
\le D(Q\Vert P)\le h.
```


For clarity the first difference, joint divergence minus the sum, is $`D(Q\Vert\prod Q_e)`$ where $`Q_e`$ are the marginals. Write $`d_p(x)=x\log(x/p)+(1-x)\log((1-x)/(1-p))`$, with $`0\log0=0`$. The sharp Bernoulli inequality is

```math
(x-p)^2\le\kappa(p)d_p(x).
```


This is the relative entropy form of the [Kearns–Saul bound](https://web.stanford.edu/class/ee377/lecture-notes.pdf#page=185). Here is a direct proof. At $`p=1/2`$ use $`d_p''(x)\ge4`$ with limiting equality at the center. By reflection assume $`p<1/2`$. The difference $`g(x)=d_p(x)-(x-p)^2/\kappa(p)`$ is symmetric about $`1/2`$, with $`g(p)=g'(p)=g'(1/2)=0`$. Its second derivative $`1/(x(1-x))-2/\kappa(p)`$ is strictly decreasing on $`(0,1/2)`$. Thus $`g'`$ is strictly concave there, negative before $`p`$ and positive between $`p`$ and $`1/2`$. This proves the inequality, with equality also at $`1-p`$. Summing proves the claim.

## Constant expected degree

Use the rooted tree profiles of [the direct algorithm](RANK.md). For fixed $`n`$, set aside $`\lfloor\mathbb E C_T\rfloor`$ disjoint blocks of $`|T|`$ positions for each shape $`T`$, with a fixed rooted tree drawn on each block. These fit since $`\sum_T |T|\mathbb E C_T=n`$. Denote the union of the prescribed tree edges by $`F`$.

For each input class choose a representative maximizing the number of edges in $`F`$, breaking ties by a fixed total order. This is a canonical rule. For a labeled sample the forest algorithm lets us realize at least $`\min(C_T,\lfloor\mathbb E C_T\rfloor)`$ copies for each type simultaneously. Thus by the variance and shape bounds there,

```math
\mathbb E |F\setminus E(C(X))|
\le\sum_T |T|\,\sqrt{\operatorname{Var}(C_T)}=o(n/\log n).
```


Rounding the counts costs at most $`K`$ times the number of types, also $`o(n/\log n)`$ with $`K`$ as in that proof. The expected loss from the input rank to the number of edges in the pieces is $`O(n\log\log n/(\log n\log\log\log n))`$. Both canonical outputs therefore contain all but the stated expected error of a common target of the required size. The upper bound on $`\mathbb E M`$ from the same proof gives the conclusion.
