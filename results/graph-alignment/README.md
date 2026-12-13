# Near-optimal matching of two independent sparse graphs in nearly quadratic time

**Vincent Zhu** (research direction) and **OpenAI Codex** (algorithm, proof and implementation)

13 December 2026 · Version 7 · Proposed proofs

**Novelty.** We believe the single deterministic near-quadratic algorithm with vanishing relative loss in the stated sparse regime is new. [Comparison with prior work, 13 December 2026](../../PRIOR-WORK.md#sparse-graph-alignment)

[Algorithm and running time](ALGORITHM.md) · [Reference implementation](match.py) · [Verification](CHECKS.md)

### Companion results

* [The regular graph construction](REGULAR.md) gives a sharp surplus and randomized polynomial-time algorithm for slowly growing degree, with [tools](REGULAR-TOOLS.md), [code](regular.py) and [checks](REGULAR-CHECKS.md). See [the full growing-degree range](REGULAR-RANGE.md) and [the optimum with separate labeling](REGULAR-TEMPLATE.md).

* [Canonical labeling](CANONICAL.md) gives [an alternative Lean proof of a known finite theorem](LABEL-CHECKS.md#earlier-proofs-of-the-finite-theorem) and a common leading loss for every rule on independent uniform graphs. In the [worst case](WORST.md), nearly identical inputs can look almost as different as independent random graphs after labeling.
* [Labeling lists](DENSE.md) determine the benefit of comparing several separately chosen representatives. [The square-root boundary](LABEL-BOUNDARY.md) and [sparse paired lists](LABEL-SPARSE.md) give the corresponding transition laws.

* [Matching spanning forests](FORESTS.md) determines the leading edit distance at bounded expected degree. It includes a [direct quadratic algorithm](RANK.md), [code](forest.py) and [verification](MERGES.md).
* [The critical window](THRESHOLD.md) gives the first-order optimum and the exponential count of high-scoring alignments. It also covers dense inputs, including constant edge probabilities.
* [Online matching](ONLINE.md) determines the performance lost when the first graph arrives one vertex at a time. At sparse power laws this gives [integer steps and sharp upper-tail rates](STAIRCASE.md).
* [Stability](STABILITY.md) shows that resampling a fixed positive fraction of one graph changes almost every vertex image of near-optimal matchings.
* [Checking these claims](TRIMMING.md) describes the finite Lean lemma and numerical examples.

### Result

For graphs $`X,Y`$ on $`[n]`$, the overlap of a bijection $`\pi`$ is the number of unordered edges of $`X`$ sent to edges of $`Y`$. Let $`M`$ be the largest overlap. We count word operations with $`O(\log n)`$ bits per word, given the two adjacency matrices.

**Theorem.** There is a single deterministic $`O(n^2\log n)`$ algorithm, given neither a density nor an accuracy parameter, with the following property. Suppose $`X,Y`$ are independent $`G(n,p)`$ graphs,

```math
np\longrightarrow\infty,\qquad np^2=o(\log n).
```


Writing $`L=\log n`$, $`b=\log(L/(np^2))`$, its overlap $`Z`$ satisfies

```math
Z=(1+o_{\mathbb P}(1))\,\frac{nL}{b},\qquad
M=(1+o_{\mathbb P}(1))\,\frac{nL}{b}.
```


In particular for fixed $`1/2<\alpha<1`$ and $`p=n^{-\alpha}`$, it finds $`(1+o_{\mathbb P}(1))n/(2\alpha-1)`$ common edges. The runtime bound holds on **every** input. The success guarantee is for the random model.

[Ding, Du and Gong](https://arxiv.org/pdf/2210.07823v1#page=6) established the optimal scale in that power-law range and gave an approximation scheme. On page 6 they ask if one fixed polynomial exponent can suffice as the approximation approaches one. This gives a positive answer. [Du, Gong and Huang](https://arxiv.org/abs/2307.06590) give the sparse optimum in Theorem 1.1(i) for $`p\ge\log n/n`$ and a polynomial-time scheme in Theorem 1.2. Their Proposition 3.1 uses an online greedy algorithm near the upper boundary. Our procedure is offline and also covers $`np\to\infty`$ below $`\log n`$. At $`np^2\asymp \log n`$ the algorithmic guarantee above no longer applies. See [the critical result](THRESHOLD.md).

### The idea

We keep the idea of extending a match by trees whose leaves are already matched. We fix all such leaves in advance, in separate sets of vertices called anchor pools. A path through fresh vertex pools carries carefully spaced requirements for neighbors among the anchors. Every collection of large unused subsets still supports a matching pair of paths, simultaneously. This avoids conditioning on the choices of previous matches.

The same spacing puts a limit on the number of path prefixes to examine. The implementation stores reachable pairs and deletes them as vertices get used. Two simpler procedures cover the limiting densities.

### Common upper bound

For any fixed correspondence the overlap has binomial distribution with mean $`\mu=\binom n2p^2`$. Take $`u=(1+\epsilon)nL/b`$ for any fixed $`\epsilon>0`$. As $`b\to\infty`$,

```math
\log\frac{u}{e\mu}=b-\log b+O(1).
```


The binomial upper tail $`(e\mu/u)^u`$ times $`n!`$ tends to zero. We now prove the lower bound. By passing to subsequences we can assume $`\alpha_n=-\log p/L`$ converges to some $`\alpha\in[1/2,1]`$.

### Interior densities

Suppose $`1/2<\alpha<1`$. Put $`\beta=2\alpha_n-1`$ and $`x_n=1/\beta-1`$. Fix two positive integers $`h\ge2`$ and $`t\ge2`$. Identify the first $`\lfloor n/h\rfloor`$ vertices in the two graphs by the identity. Split the remaining vertices into $`t`$ equal fresh pools in each graph, setting aside fewer than $`t`$ leftovers.

Let $`B=\max(2,\lceil\log_2\lceil\log_2 n\rceil\rceil)`$, for $`n\ge2`$. Take

```math
x=x_n-\frac{\log B}{t L},\qquad
R_i=\lceil ix\rceil,\qquad r_i=R_i-R_{i-1}\quad(1\le i\le t).
```


For all large $`n`$, $`x>0`$. The algorithm tries these counts without knowing $`p`$, as explained in [the implementation analysis](ALGORITHM.md). Divide the identified vertices as evenly as possible into $`R_t`$ pools, one per required leaf. All pools have linear size since $`t,h`$ are fixed and the counts remain bounded.

A witness chooses one fresh vertex in each pool in each graph and one vertex in each anchor pool, the latter shared by the two graphs. In each graph the fresh vertices must form a path in pool order. At position $`i`$ require the $`r_i`$ edges to its designated anchor vertices. Thus a witness matches $`t`$ fresh vertices with a gain of $`t-1+R_t`$ common edges. Different matches may reuse anchors. All counted edges have a fresh endpoint and are distinct across disjoint fresh paths.

**Uniform availability.** Fix $`\gamma>0`$ smaller than the limiting fresh pool fraction. With probability tending to one, for every choice of subsets of at least $`\gamma n`$ fresh vertices in each pool on each side, some witness uses only those subsets and the given anchors.

To prove this, fix the subsets. Let $`\mu_*`$ be the expected number of witnesses. Let $`\Delta_*`$ sum the joint probabilities over ordered pairs of witnesses sharing at least one required edge variable, including identical pairs. [Janson's inequalities I and II](https://yufeizhao.com/pm/fa20/probmethod_notes.pdf#page=90) give

```math
\Pr(\text{none})\le\exp(-\mu_*^2/(2\Delta_*)).
```


Indeed the diagonal contributes $`\mu_*`$. We show $`\Delta_*/\mu_*^2=o(1/n)`$ uniformly. This suffices for a union bound over at most $`4^n`$ subset choices.

For two independent uniform candidate tuples, let $`S,T`$ be the sets of coincident fresh positions in the two graphs respectively. Let $`a`$ be the number of coincident anchor positions, and $`e_1,e_2`$ the counts of shared required edges in the two graphs. For each specified pattern of coincidences the contribution to $`\Delta_*/\mu_*^2`$ is at most

```math
O(1)n^{-|S|-|T|-a+\alpha_n(e_1+e_2)}.
```


In fact each coincident choice costs $`O(1/n)`$ and each shared edge gives a factor $`1/p`$. Disjoint pools ensure edges from different positions cannot coincide. There are only boundedly many patterns, and we only count $`e_1+e_2\ge1`$.

If $`S\ne\varnothing`$, let $`c`$ be the number of its interval components. Its shared path edges number $`|S|-c`$. In each interval of length $`v`$ the number of required leaves is at most $`\lceil vx\rceil<vx+1`$. Hence

```math
e_1\le |S|-1+a,\qquad e_1\le(1+x)|S|.
```


It follows that

```math
2|S|+a-2\alpha_n e_1
=(|S|+a-e_1)+(|S|-\beta e_1)
\ge 1+\frac{\beta\log B}{t L}.
```


If both sets are nonempty, average with the same inequality for $`T`$. This gives a contribution $`O(n^{-1}B^{-\beta/t})=o(1/n)`$. If only $`S`$ is nonempty then $`e_2=0`$, $`e_1\ge1`$ and $`|S|+a-\alpha_n e_1\ge 1+(1-\alpha_n)`$. The other case is symmetric. This proves uniform availability.

Repeatedly take any available witness and remove its fresh vertices. The same number remains in each fresh pool at every step. Thus all but at most $`t\gamma n+O(t)`$ fresh vertices are matched by witnesses with high probability. Their gain per matched vertex is at least $`1+x-1/t`$. First choose $`h`$ and $`t`$ large and then $`\gamma`$ small. This approaches the required coefficient $`1/(2\alpha-1)`$ to arbitrary fixed accuracy. Each fixed choice passes the [work limits](ALGORITHM.md) with probability tending to one.

### Upper boundary of the sparse regime

Let $`\alpha=1/2`$, so $`b\to\infty`$ and $`b=o(L)`$. Use a fixed anchor fraction $`1/h`$ as above. For every pair of fresh vertices, one from each graph, give it weight equal to the number of their common anchors. Process pairs in decreasing weight, accepting them whenever both vertices are still free. Fix $`0<\epsilon<1`$ and let $`k=\lfloor(1-\epsilon)L/b\rfloor`$. We claim every two fresh subsets of size at least $`\gamma n`$ have a pair of weight at least $`k`$, with high probability.

For this proof only, partition the anchors into $`k`$ pools with sizes $`m_i\ge m_0=\lfloor\lfloor n/h\rfloor/k\rfloor`$. Count witnesses consisting of one pair and one common neighbor from each pool. Use the same normalized Janson sum as above. Sharing exactly one fresh vertex contributes at most

```math
\frac{2}{\gamma n}\left[\left(1+\frac1{m_0p}\right)^k-1\right]=o(1/n),
```


because $`k^2/(np)=o(1)`$. Sharing both contributes at most

```math
\frac{1}{(\gamma n)^2}\left(1+\frac1{m_0p^2}\right)^k=o(1/n).
```


Indeed a common anchor gives a factor $`p^{-1}`$ or $`p^{-2}`$ respectively and a coincidence probability $`1/m_i`$. With one shared vertex we must have at least one anchor coincidence. In the second estimate the log of the parenthesis is at most $`b-\log b+O_h(1)`$, so its $`k`$th power is at most $`n^{1-\epsilon+o(1)}`$. Pairs without a shared fresh vertex have no common edge. The union bound follows as before.

At the end of processing weights at least $`k`$, the unused subsets can therefore have size at most $`\gamma n`$ each. This earns at least $`k((1-1/h-\gamma)n-O(1))`$ common edges. Take $`h`$ large and then $`\gamma,\epsilon`$ small.

### Lower boundary

Let $`\alpha=1`$. The target is $`(1+o(1))n`$. Use no anchors. In each graph separately partition into $`t`$ equal pools, up to fewer than $`t`$ leftovers. Make any maximal matching between each two consecutive pools. With high probability every maximal matching leaves fewer than $`\gamma n`$ vertices unused on each side, since the probability of two such subsets with no edge between them is at most $`4^n\exp(-p\gamma^2 n^2)`$. Thus at least $`\lfloor n/t\rfloor-(t-1)\gamma n`$ vertex-disjoint paths run all the way through the pools in each graph. Pair these paths in order to gain $`t-1`$ edges per path. Taking $`t`$ large and then $`\gamma`$ small proves this case.

All procedures complete any remaining bijection arbitrarily and the algorithm returns the best actual overlap. The estimates for fixed choices imply convergence in probability since the same algorithm eventually tries each required choice. Together the three subsequence cases prove the theorem.
