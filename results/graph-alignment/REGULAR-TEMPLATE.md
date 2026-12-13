# A deterministic template captures half the slow-degree surplus

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 6 · Proposed proof

Let $`G`$ be uniform simple $`d`$-regular on $`n`$ vertices, $`nd`$ even, $`d\to\infty`$, $`\log d=o(\log n)`$. Put $`s=n\log d/\log n`$. There are deterministic graphs $`T=T_{n,d}`$ of maximum degree three with

```math
|E(T)|=n+(1+o(1))s,\qquad
\mathbb E\min_\pi |E(T)\setminus E(\pi G)|=o(s).
```

The same template works for two independent samples. For any separate canonical rules, each seeing just its own graph, the optimum expected number of common edges is consequently, with the upper bound proved below,

```math
n+(1+o(1))s.
```

Thus a single representative chosen before seeing the partner gives half of the first-order surplus available [jointly](REGULAR.md). The template is an existence result. We impose no computational bound on the choice of canonical representative.

## Upper bound for separate rules

Let $`w_e`$ be the edge probabilities of one relabeled output and $`Q=\sum w_e^2`$. By Cauchy–Schwarz it suffices to bound $`Q`$ for every rule. Let $`m=nd/2`$. In a uniform pairing any $`j\le m`$ prescribed distinct edges have simultaneous probability at most $`(2ed/n)^j`$. Indeed summing over the choices of half-edges costs at most $`d^{2j}`$, and the denominator is the product of the $`j`$ largest odd numbers up to $`nd-1`$. Its geometric mean is at least that of all $`m`$ odds, hence at least $`(m!)^{1/m}\ge m/e`$. Conditioning on simplicity costs a single factor $`\exp(o(n))`$ by [the pairing estimate](REGULAR-TOOLS.md).

For $`a=\log(n/d)`$, expand the product for the exponential of the weighted score on a fixed permutation. The coefficients are nonnegative, so

```math
\log\mathbb E\exp\left(a\sum_{e\in E(G)}w_e\right)
\le o(n)+(2ed/n)\sum_e(e^{aw_e}-1)
\le o(n)+2e Q .
```

Indeed $`e^{ax}-1\le ax+e^a x^2`$ for $`0\le x\le1`$ by the series, and $`(d/n)a\sum w_e=ad^2/2=o(n)`$. The expected weighted score of the rule itself is $`Q`$. Taking the sum of exponentials over all $`n!`$ choices and applying Jensen gives

```math
(a-2e)Q\le\log(n!)+o(n).
```

Dividing and using $`\log d\to\infty`$, $`\log d=o(\log n)`$ gives $`Q\le n+(1+o(1))s`$.

## Setting aside trees for the prescribed endpoints

Fix a large integer $`k`$ and let $`\eta=1/k`$, $`L=\log n/\log d`$, $`u=\lfloor n/k\rfloor`$. Use the [partition procedure](REGULAR-TOOLS.md) with **three** distinct designated vertices per block instead of two, to get disjoint sets $`A,B,C`$ of size $`u`$. Every vertex has at least $`\rho d=d/(4k)`$ neighbors in each. The same proof applies with a factor three instead of two in the event bound. Use a Hamilton cycle on $`A`$ to order its positions, with any fixed convention. Keep $`B`$ untouched for the final completion. The ordinary pool is the complement of $`A\cup B\cup C`$.

Define

```math
t_1=\lceil(1+\eta)L\rceil,\quad
t_2=\lceil 2\eta L\rceil,\quad t=t_1+t_2,\qquad
R=\left\lfloor (1-5\eta)n/t\right\rfloor.
```

Take the first $`R`$ and the next $`R`$ positions on the anchor cycle as left and right endpoints. They fit for all large $`n`$. The template consists of that cycle, $`R`$ disjoint additional paths between the two lists of positions according to a bijection to be chosen, and a cycle on the unused positions. Each path will have $`t+2\ell`$ internal vertices, where $`b=2^\ell`$ is the largest power of two at most $`\xi t`$ for a sufficiently small fixed $`\xi=\xi(k)>0`$. Thus $`\ell=o(t)`$, the last cycle fits with room to spare, the maximum degree is three and the template has $`n+R`$ edges.

For every endpoint embed a separate full binary tree with $`b`$ leaves and depth $`\ell`$, rooted at that endpoint with all nonroots in $`C`$. This can be done before deciding which endpoints to pair. Here are the details ensuring disjointness. For some fixed $`\zeta>0`$ every set $`U`$ of at most $`\zeta n`$ vertices in the host (endpoints and $`C`$) has at least $`4|U|`$ neighbors in $`C`$, with high probability. For sizes up to $`\lfloor\gamma n/d\rfloor`$ use the [small-set estimate](REGULAR-TOOLS.md) and the minimum degree into $`C`$. Beyond that size use the bound on a subset of size $`\lfloor\gamma n/d\rfloor`$ to get at least $`\lambda\gamma n/2`$ neighbors. Take $`\zeta\le\lambda\gamma/8`$. Let $`m_0`$ count all vertices of the trees, at most $`4Rb`$, and choose $`\xi`$ at most $`\zeta/8`$ so that $`2m_0\le\zeta n`$.

For completeness use the following tree extension argument of [Friedman–Pippenger type](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v15i1r127/0). Starting with the isolated roots, maintain for every $`U`$ of size at most $`2m_0`$ in the host

```math
|\Gamma(U)\cap(C\setminus V(J))|
\ge 3|U|-\sum_{v\in U}\deg_J(v),
```

where $`J`$ is the forest placed so far and unused vertices have degree zero. This holds initially. While there are vertices to add it holds strictly for $`m_0\le |U|\le2m_0`$ by expansion. To attach a new leaf to $`x`$, take the union $`Z`$ of all tight sets omitting $`x`$. It is tight and has size below $`m_0`$. Indeed the slack is submodular by the union-of-neighborhoods formula. Two tight sets of size below $`m_0`$ have union of size at most $`2m_0`$, so that union and their intersection are tight by nonnegativity. Iterate, starting with the empty set.

Applying the inequality to $`Z\cup\{x\}`$ gives at least $`3-\deg_J(x)\ge1`$ free neighbors of $`x`$ outside the neighborhood of $`Z`$. Attaching one preserves the inequality, since the left side falls by at most one, every tight set omitting $`x`$ is protected, and the right side falls on all sets containing $`x`$. This constructs all the trees. Fix a choice independently of the future pairing.

## Reaching almost every possible partner

Fix **any** subset $`S`$ of at least $`\eta n`$ ordinary vertices. Split it deterministically in two nearly equal parts. As in [the relation argument](REGULAR.md), peel each to a core $`F_i`$ of size at least $`\eta n/4`$ and minimum degree at least $`\rho' d`$, with $`\rho'=\eta/16`$. Call a leaf good for side $`i`$ if it has at least $`\rho'd`$ neighbors in that core. All but $`O_k(n/d)`$ vertices are good for each side. Thus all but $`O_k(n/(db))=o(R)`$ of the left endpoints have a good leaf for side one, and similarly for the right and side two. Choose one such leaf per eligible endpoint.

From each eligible left endpoint one can reach all but at most $`h=\lceil n^{1-\eta}\rceil`$ of the eligible right endpoints by the prescribed number of internal vertices. To prove this, start from its chosen leaf and build $`t_1`$ disjoint layers in $`F_1`$ reaching a positive fraction of $`n`$ in the last layer. From any $`h`$ of the chosen right leaves build $`t_2`$ layers in $`F_2`$ reaching a positive fraction too. This is precisely the layer construction of [the relation proof](REGULAR.md) starting at size $`1`$ or $`h`$ respectively. The logarithms of the growth ratios divided by $`\log d`$ tend to $`1/(1+\eta)`$ and $`1/2`$ respectively, strictly between zero and one. Hence the small-set expansion supports the same rounding and pruning up to size $`\lfloor\gamma n/d\rfloor`$ in each penultimate layer. The final layers are disjoint. They have an edge between them by the [large-set property](REGULAR-TOOLS.md). Tracing back and appending both root-to-leaf paths gives a simple path through exactly $`t`$ ordinary and $`2\ell`$ tree vertices. This proves the claim by testing any $`h`$ alleged failures. The ordinary path uses only $`S`$ and the tree portions use just the two designated trees.

## A random assignment followed by a fixed template

Choose the bijection from left to right positions uniformly and independently. With probability tending to one over this choice, simultaneously for every $`S`$ as above, fewer than $`\eta R`$ prescribed pairs cannot be routed individually using their trees and $`S`$. In fact the ineligible endpoints on both sides account for $`o(R)`$ pairs. For a fixed set of $`j=\lfloor\eta R/2\rfloor`$ eligible left endpoints, the probability that all are paired to eligible failures is at most $`(h/(R-j))^j`$ by successive reveals. Thus the union bound is at most

```math
2^{n+R}\left(\frac{h}{R-j}\right)^j
=\exp(-\Omega_k(n\log d)).
```

Here $`\log(R/h)=(\eta+o(1))\log n`$ and $`R\asymp_k n\log d/\log n`$. All graph-dependent choices above are made without the random bijection.

Repeatedly route any available prescribed pair and remove it and its ordinary interior from further use. The remaining ordinary pool always has size at least $`\eta n`$, since $`Rt\le(1-5\eta)n`$. Distinct pairs have disjoint trees. Thus fewer than $`\eta R`$ pairs remain unrouted. The unmatched vertices still contain $`B`$, so find a Hamilton cycle on them using the adaptive lemma. Place consecutive segments of it in the missing path interiors, and the remaining segment on the template's remaining cycle. This loses at most two attachments per failed pair and one closing edge. The number of missing template edges is at most $`2\eta R+1`$ on success.

The expectation has the same bound up to $`o(R)`$. To detail the tail control, the large-set and internal-degree conclusions used here have exponential errors, and the small-set union bound is $`O(n^{-2})`$ for sufficiently large $`d`$. The resampling cap costs $`O(1/n)`$ and the sparse expansion and closing-edge estimates in the Hamilton lemma cost $`O(n^{-2})`$ or less (sum $`(j/n)^{2j}`$ by separating $`j=1`$, $`2\le j\le\sqrt n`$, and larger $`j`$). These bounds also hold for the final subset depending on the chosen pairs when using fresh Hamilton randomness. On failure charge all $`n+R`$ edges. Since $`R\to\infty`$ this adds $`o(R)`$.

Average over the random bijection and take one fixed template with at most this expected minimum loss. For each input class choose a representative maximizing the number of present template edges, with fixed tie breaking. Two independent samples then share at least $`n+R-4\eta R-2-o(R)`$ edges in expectation. Finally $`R/s\to(1-5\eta)/(1+3\eta)`$ for fixed $`k`$. Let $`k`$ tend to infinity by a diagonal choice of templates. This proves both assertions.

In particular the smallest possible expected edit loss from using one common canonical rule is $`(2+o(1))s`$. For this deduction the joint optimum $`M`$ also satisfies $`\mathbb E(M-n)\sim2s`$. Its upper tail at any fixed factor above that surplus is $`\exp(-\Omega(n\log d))`$ by [the union bound](REGULAR.md), and $`M\le nd/2`$. The expectation of $`(n-M)_+`$ is at most the sum of the two expected template shortfalls, hence $`o(s)`$. Now apply the convergence in probability of the joint optimum and [the edit identity](CANONICAL.md).
