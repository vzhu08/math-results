# Near-maximal loss on a small set of nearly identical graphs

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 5 · Proposed proof

[The canonical labeling question](CANONICAL.md) depends on the input distribution. Here we allow the distribution to depend on the rule. For a fixed number of edges we obtain the asymptotically largest possible expected loss under independent draws from a common law. Even a law concentrated on graphs within a small edit distance of one another suffices.

## Result

Let $`N=\binom n2`$ and let $`C`$ choose one representative of each isomorphism class of simple graphs on $`n`$ vertices. Let $`d`$ count the symmetric difference of edge sets in the displayed labels, and let $`d_*`$ be the minimum after relabeling. For a distribution $`P`$ on graphs with exactly $`m`$ edges write

```math
g(C,P)=\mathbb E_{X,Y\ \mathrm{iid}\ P}
   [d(C(X),C(Y))-d_*(X,Y)],\qquad U=2m(1-m/N).
```

Always $`0\le g(C,P)\le U`$. Indeed the expected displayed difference is $`2\sum_e x_e(1-x_e)`$ where $`x_e`$ are the output edge probabilities and $`\sum_e x_e=m`$.

**Theorem.** If $`s=\min(m,N-m)`$ satisfies $`s/n\to\infty`$, then for **every** rule $`C`$ there exists a law $`P`$ such that

```math
g(C,P)=(1-o(1))U .
```

The support can have size and displayed diameter both $`o(s)`$ in the **input** labels. For any fixed $`\epsilon>0`$, loss at least $`(1-\epsilon)U`$ is possible with both bounds $`O_\epsilon(n)`$ for all sufficiently large $`n`$. One can also make $`P`$ invariant under relabeling by uniformly permuting each draw. This retains the loss, the number of supported classes and the diameter under $`d_*`$.

In particular for $`m=\lfloor N/2\rfloor`$ the worst iid loss is asymptotic to $`N/2`$ for every rule. This is also an upper bound without fixing $`m`$, since $`2x(1-x)\le1/2`$. The order of quantifiers matters. Given a small cluster in advance, a rule can align every graph to a fixed center and incur at most twice the cluster diameter in displayed distance.

There is a simultaneous version. Fix $`a\ge1`$ rules and an odd prime $`k`$ and set $`D=an(k-1)`$. For any fixed $`a,k`$ the same law, of support size and displayed input diameter at most $`D+1`$, gives each rule

```math
g(C,P)\ \ge\ U-2s/k-o(s).
```

The error here is uniform in the rules. The supremum for one rule follows by choosing $`k`$ large, since $`U\ge s`$, then using a diagonal choice of fixed primes for the little-oh assertion.

The setting differs from the stability of learned representations studied by [Dong et al.](https://arxiv.org/abs/2309.00738) and the topological obstructions for continuous canonicalization studied by [Dym, Lawrence and Siegel](https://proceedings.mlr.press/v235/dym24a.html). Our data are unweighted finite graphs. We construct a continuous parameter space to obtain a distribution with a quantitative discrete loss.

## A supply of graphs

By complementation, including conjugating each rule by complementation, suppose $`m=s\le N/2`$. Let the cyclic group $`G`$ of order $`k`$ act on the vertices in $`\lfloor n/k\rfloor`$ disjoint regular orbits and fewer than $`k`$ leftovers, which are fixed. Label vertices inside each regular orbit by their group coordinate. Use only edge positions $`E`$ with at least one nonleftover endpoint. On these the induced group action is free. A nonidentity element fixes no nonleftover vertex, and has odd order so cannot exchange endpoints. Write $`N_0=|E|=N-O_k(1)`$.

Let $`Q`$ be the join of $`D+1`$ copies of the discrete set $`G`$. Its vertices are $`(i,g)`$, and a simplex takes at most one vertex from each copy. Translation in the second coordinate acts freely on its realization. Its dimension is $`D`$ and it is $`(D-1)`$-connected. For the latter, joining a space to $`k`$ points gives $`k`$ cones with a common base. Collapsing one contractible cone gives a wedge of $`k-1`$ suspensions, so induction gives a wedge of $`D`$-spheres.

For each $`e\in E`$ give the vertices of $`Q`$ real scores $`w_e(i,g)`$ and extend affinely over each simplex. Enforce $`w_{he}(i,hg)=w_e(i,g)`$ for $`h\in G`$. Give independent standard Gaussian values to the orbits of these simultaneous actions on triples. On **each fixed maximal simplex**, the row vectors of scores of the $`N_0`$ edges at the $`D+1`$ vertices are independent identically distributed vectors with independent entries. In fact any two distinct triples used there belong to different orbits, because their copy indices must agree to be translates, and the simplex selects just one group element in each copy.

At a parameter point take the graph of the $`m`$ highest scores, allowing arbitrary choices at a tie. Almost surely no more than $`D+1`$ scores can be tied at any point. On any maximal simplex $`D+2`$ equal scores require a nonzero barycentric vector annihilated by the $`D+1`$ differences of their rows from the first. These differences have full rank almost surely, and only finitely many selections are involved.

We can choose the scores so that **all** resulting graphs $`H`$ satisfy, for every vertex permutation $`\pi`$,

```math
R(H,\pi)=\#\{e\in H:\pi e\ne e,\ \pi e\in H\}\le m^2/N+o(m).
```

Here and below a graph in a set expression denotes its edge set. We prove this uniform estimate before using the topology.

### A single random graph

Let $`H`$ be uniform among $`m`$-subsets of $`E`$. For fixed $`\pi`$, $`\mathbb E R\le m(m-1)/(N_0-1)\le m^2/N_0`$. If $`m\ge n^{3/2}`$, the probability of exceeding the mean by $`t`$ is at most $`\exp(-t^2/(32m))`$. Indeed exchanging one selected and one unselected position changes at most four indicators. In sequential sampling without replacement the conditional expectations for two possible next draws differ by at most four, by coupling the completions by a swap. Apply the bounded-increment martingale inequality. Taking $`t=C\sqrt{mn\log n}`$ gives error $`o(m)`$ with failure probability at most $`\exp(-A n\log n)`$ for any required fixed $`A`$ by increasing $`C`$.

If $`m<n^{3/2}`$, count just the directed pairs $`e,\pi e`$ of distinct positions in $`E`$. As undirected edges with multiplicity on the position set, they have maximum degree two, so split them greedily into three matchings. If $`R\ge3t`$, some matching has at least $`t`$ pairs with both endpoints selected. Thus

```math
\Pr(R\ge3t)\le3\binom{N_0}{t}(m/N_0)^{2t}
\le3\left(\frac{e\,m^2}{N_0 t}\right)^t.
```

Take $`t=\lceil C(n+m\sqrt{m/N_0})\rceil=o(m)`$. The parenthesis is $`O(n^{-1/4})`$, and again the failure probability is at most $`\exp(-A n\log n)`$ for any fixed $`A`$ by choosing $`C`$ large enough. This stronger tail is useful when $`m/n`$ diverges very slowly.

### Uniformly over the parameter space

There are $`k^{D+1}`$ maximal simplices. On one such simplex the order changes only on the $`\binom{N_0}2`$ equality hyperplanes, so at most $`\exp(O_{a,k}(n\log n))`$ strict orders occur. Indeed $`b`$ hyperplanes in dimension $`D`$ have at most $`\sum_{j=0}^D\binom bj`$ regions by adding one hyperplane at a time and counting its induced regions in dimension $`D-1`$.

For each maximal simplex **separately**, condition on the unordered collection of row vectors, recorded in lexicographic order. The attainable strict orders of these vectors are determined by this collection. For example, one can test for witnesses with rational barycentric coordinates by openness. Their assignment to the edge positions is uniform. Thus the graph for any one attainable strict order of the vectors is a uniform $`m`$-subset of $`E`$. A union bound over these orders and $`n!`$ permutations, then over the maximal simplices, works by the preceding estimates for sufficiently large $`A`$. For example the number of events is bounded by $`k^{D+1}n!(D+1) n^{4D}`$, so $`A=4a(k-1)+4`$ suffices. This argument uses only the marginal law on each simplex. It does not condition on the other simplices.

Every tied choice is within $`D+1`$ edge differences of a strict choice on the same maximal simplex, by arbitrarily small perturbations toward its interior, avoiding the finite union of proper hyperplanes. Only the group tied at the cutoff can matter. Each changed edge affects $`R`$ by at most two, and $`D+1=o(m)`$. This proves the claimed uniform estimate. Fix such scores.

## Forcing balanced origins

Near each point of $`Q`$ all comparisons strict at that point retain their order. Thus throughout some neighborhood the possible top sets differ only within a single group of at most $`D+1`$ edges at that point's cutoff. By compactness, an iterated barycentric subdivision is fine enough that the vertices of every new simplex lie in one such neighborhood. The subdivision respects the group action.

At each subdivision vertex $`v`$ choose a top graph $`H_v`$ and, for each rule $`C`$, a permutation $`\sigma_v`$ from output positions to input vertices, so

```math
C(H_v)=\sigma_v^{-1}H_v.
```

These choices can satisfy $`H_{gv}=gH_v`$ and $`\sigma_{gv}=g\sigma_v`$ by making them once per orbit. This uses freeness on $`Q`$ and invariance of each rule on isomorphism classes. It requires no equivariant tie breaking on graphs themselves.

Let $`W`$ be the subspace of $`\mathbb R^k`$ with coordinate sum zero, with cyclic shift action. For each rule and each of the $`n`$ output positions $`j`$ take one copy of $`W`$. At vertex $`v`$ put in this copy the unit vector indexed by the group coordinate of $`\sigma_v(j)`$ minus the uniform vector. Put zero for a leftover origin. Interpolating linearly gives a continuous equivariant map from $`Q`$ to $`W^{an}`$ of real dimension $`D`$.

This map has a zero. Otherwise normalization gives an equivariant map to the $`(D-1)`$-sphere of this representation. Its cyclic action is free since $`k`$ is prime and every nonidentity element permutes all $`k`$ coordinates transitively in each summand. This contradicts [Dold's theorem, as stated by Blagojević and Ziegler, p. 10](https://arxiv.org/pdf/1605.07321v3#page=10). The target is a free finite group complex, for example by taking the boundary of a full-dimensional invariant polytope around zero and its barycentric subdivision, followed by radial projection.

Use the barycentric coordinates of a zero in its subdivision simplex as a probability law on its vertices. Push it forward under $`v\mapsto H_v`$ to get $`P`$. Its support has size at most $`D+1`$ and input diameter at most $`D+1`$. For each rule and each output position, the total probability of any one nonleftover group coordinate is the probability of a nonleftover origin divided by $`k`$. In particular **any specific nonleftover vertex** occurs there with probability at most $`1/k`$.

## Counting the loss

Fix one rule and draw independent vertices $`v,w`$ from the barycentric law. Put $`\pi=\sigma_w\sigma_v^{-1}`$, taking input vertices at $`v`$ to their partners at $`w`$. The overlap of the two displayed outputs is

```math
|\pi H_v\cap H_w|\le|\pi H_v\cap H_v|+D+1 .
```

The nonfixed contribution is at most $`m^2/N+o(m)`$ by the uniform estimate. A fixed unordered pair either consists of two fixed vertices or is a transposition. Transpositions contribute at most $`n/2`$. Condition on $`v`$. Every edge of $`H_v`$ has a nonleftover endpoint $`i`$, and

```math
\Pr(\pi i=i\mid v)=\Pr(\sigma_w(\sigma_v^{-1}i)=i\mid v)\le 1/k .
```

So both endpoints are fixed on at most $`m/k`$ edges in conditional expectation. The expected displayed distance is at least $`2m-2m^2/N-2m/k-o(m)`$. The best edit distance is always at most $`D+1=o(m)`$. This proves the simultaneous theorem. It also explains why no independence among the coordinates of a canonical output is needed.

## Fixed lists

If one chooses two fixed-length lists of canonical rules to minimize worst iid loss, comparing every pair and keeping the best for each input, that minimax loss is still $`(1-o(1))U`$. Use all the rules in the construction. The origin bound holds just as well for different rules on the two independent draws. The uniform nonfixed estimate still holds pointwise for every comparison. For the fixed-vertex part bound the maximum by the sum of the counts over the $`M`$ comparisons, giving expected contribution at most $`Mm/k`$. Thus the same lower bound holds with $`2Ms/k`$ in place of $`2s/k`$, and we can choose $`k`$ arbitrarily large for each fixed $`M`$. For the matching upper bound, a fixed rule used on both sides gives $`U`$ as a bound if it appears on both lists. More generally, for the best design of the lists one can always repeat that rule.
