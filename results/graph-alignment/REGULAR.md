# The surplus in aligning two random regular graphs

**Vincent Zhu** (research direction) and **OpenAI Codex** (algorithm and proof)

13 December 2026 · Graph alignment, version 6 · Proposed proof

[D'Ascenzo and Michielan, pp. 27–28](https://arxiv.org/pdf/2610.41735v1#page=27) ask about varying degree and about finding a surplus of order $`n/\log n`$ in polynomial time. Their fixed-degree bounds for independent uniform simple regular graphs use a count of common cores and a construction with short cycle factors. We obtain a sharp asymptotic for slowly growing degree and a polynomial-time result for all sufficiently large fixed degrees. The construction aligns paths between vertices of a previously matched cycle.

## Theorem

Let $`X,Y`$ be independent uniform simple $`d`$-regular graphs on $`[n]`$, with $`nd`$ even. Let $`M`$ be the maximum number of common edges after relabeling. There is a single randomized algorithm with polynomial worst-case running time whose overlap $`Z`$ satisfies the following conclusions. All logs are natural.

* If $`d\to\infty`$ and $`\log d=o(\log n)`$, then

```math
\frac{Z-n}{n\log d/\log n},\quad
\frac{M-n}{n\log d/\log n}\ \longrightarrow\ 2
```

in probability. Equivalently the optimal edge edit distance is $`nd-2n-(4+o_{\mathbb P}(1))n\log d/\log n`$.
* More quantitatively, for every $`\epsilon>0`$ there is $`d_0(\epsilon)`$ such that for **each fixed** $`d\ge d_0(\epsilon)`$, with high probability

```math
(2-\epsilon)n\frac{\log d}{\log n}
\ \le\ Z-n\ \le\ M-n\ \le\
(2+\epsilon)n\frac{\log d}{\log n}.
```

This does not determine the constant for an individual fixed degree. It gives an algorithmic order result, for example with lower coefficient $`\log d`$ in units of $`n/\log n`$, for all sufficiently large fixed $`d`$. The small fixed degrees including three remain outside the argument.

The second input's labeling can be chosen by inverting the computed bijection. Neither input needs an initial factorization. All auxiliary probability and algorithmic estimates are proved in [the regular graph lemmas](REGULAR-TOOLS.md). See [the implementation](regular.py) and [checks](REGULAR-CHECKS.md), [the full growing-degree range](REGULAR-RANGE.md) and [the separate labeling result](REGULAR-TEMPLATE.md).

## Upper bound

A fixed set of $`m\le dn/8`$ distinct edges has probability at most $`(2d/n)^m`$ of being present by the switching bound in the lemmas. For a fixed permutation, choose any $`m`$ edges to appear in both graphs under this correspondence. Thus

```math
\Pr(M\ge m)\le n!\binom{\binom n2}m(2d/n)^{2m}
\le\exp\{n\log n-m\log n+2m\log d+m\log(2e)\}
```

when $`m\ge n`$. Taking the ceiling of $`n+(2+\epsilon)n\log d/\log n`$ proves the required upper bound for large enough $`d`$, since $`m/n\to1`$. One can work with arbitrarily small fixed $`\epsilon>0`$.

## Construction at a fixed accuracy

Fix an integer $`k\ge10`$, put $`\eta=1/k`$, and take $`d`$ sufficiently large depending only on $`k`$. Throughout, $`\log d=o(\log n)`$, allowing fixed $`d`$. Put

```math
t=\left\lceil(1/2+\eta)\frac{\log n}{\log d}\right\rceil,\quad
h=\lceil n^{1/2-\eta/2}\rceil,\quad u=\lfloor n/k\rfloor .
```


1. Choose disjoint sets $`A,B`$ of $`u`$ vertices in each graph, so every vertex has at least $`d/(4k)`$ neighbors in **each** set on its side. The [block resampling procedure](REGULAR-TOOLS.md) does this with high probability. Call $`A`$ the anchors and $`B`$ the reserve. We use subscripts $`X,Y`$ when necessary.
2. Find a Hamilton cycle on each anchor set, using **only** that induced graph and a fresh independent random tape. Identify the two cycles in a definite order. This fixes a bijection $`\phi:A_X\to A_Y`$.
3. While at least $`\eta n`$ unused ordinary vertices remain on each side (ordinary means outside $`A\cup B`$), find a simple path between two distinct anchors in each graph, with precisely $`t`$ unused ordinary internal vertices. Require the two pairs of endpoints to correspond under $`\phi`$. Match the interiors in path order and remove them from use. Anchors may be reused.
4. All remaining unmatched vertices include the reserves. On each side their induced graph has minimum degree at least $`d/(4k)`$. Apply the [Hamilton algorithm](REGULAR-TOOLS.md) with fresh randomness to each and match the cycles in order.

If any operation fails, return an arbitrary bijection for this trial. Steps 2 and 4 succeed with high probability by the adaptive induced subgraph lemma. Step 3 uses the uniform property below. Every matched vertex contributes an edge on average, with one extra per path since $`t`$ new vertices supply $`t+1`$ common edges. No counted edge is shared between pieces. Thus with high probability

```math
Z\ \ge\ n+\frac{n-2u-\eta n}{t}.
```

Dividing the surplus by $`n\log d/\log n`$ gives a lower coefficient at least $`(1-3/k)/(1/2+1/k)-o(1)`$. This approaches two.

## A relation on the anchors

Work first in one random graph. We prove a property simultaneous over **every** possible anchor set $`A`$ of size $`u`$ and every disjoint pool $`S`$ of size at least $`\eta n`$. On $`A`$ put the symmetric relation $`R`$ joining distinct anchors when they can be connected by a simple path with exactly $`t`$ internal vertices, all in $`S`$. Write $`R(H)`$ for the union of neighborhoods of $`H`$ in this relation.

With high probability a constant $`C=C(k)`$ works for all these choices. There is a good set $`A^+\subseteq A`$ with

```math
|A\setminus A^+|\le Cn/d,\qquad
|A\setminus R(H)|\le Cn/d\quad(H\subseteq A^+,\ |H|\ge h).
```


Here is the proof. By the [large-set estimates](REGULAR-TOOLS.md), for any set of at least $`\eta n/2`$ vertices, all but $`O_k(n/d)`$ vertices have at least $`\rho d`$ neighbors there, where $`\rho=\eta/8`$. Repeatedly delete vertices with degree below $`\rho d`$ from $`S`$ until none remain. The remaining core $`F`$ has size at least $`\eta n/2`$. Indeed if $`\lceil\eta n/3\rceil`$ deletions had been made, every deleted vertex would have too few neighbors in the then remaining pool, which is still larger than $`\eta n/2`$. This contradicts the estimate for large $`d`$. Define $`A^+`$ by requiring at least $`\rho d`$ neighbors in $`F`$.

Use the [small-set estimate](REGULAR-TOOLS.md) with $`\rho`$. There exist small constants $`\gamma,\lambda>0`$ depending only on $`k`$ such that, for any set $`U`$ of at most $`m_0=\lfloor\gamma n/d\rfloor`$ vertices with those degrees into $`F`$, its neighborhood in $`F`$ has size at least $`\lambda d |U|`$.

Start with any $`h`$ members of $`H`$ as layer zero. For layers $`i=1,\ldots,t-1`$ use sizes $`\lfloor h r^i\rfloor`$, with $`r=(m_0/h)^{1/(t-1)}`$, so the last size is precisely $`m_0`$. We have

```math
\frac{\log r}{\log d}=\frac{1/2+\eta/2}{1/2+\eta}+o(1).
```

In particular $`4\le r\le\lambda d/4`$ for all large enough $`d,n`$ in the stated range. Greedily form each new layer in $`F`$ using neighbors of the preceding layer, avoiding all earlier layers. The combined size used to date is at most twice the latest layer size, so expansion more than suffices, including rounding.

For layer $`t`$ use the same expansion once more to reach at least $`\lambda\gamma n/3`$ distinct new vertices in $`F`$. By the large-set estimate again, all but $`O_k(n/d)`$ anchors have a neighbor in that last layer. Each such anchor can be reached from a starting anchor in $`H`$ by following one vertex per layer. Discard the $`h`$ starting anchors as possible destinations to ensure distinct endpoints. Since $`h=o(n/d)`$, adjusting $`C`$ gives the claimed estimate. All paths so obtained are simple because the layers are disjoint.

## Why two relations must agree

The paths in the two graphs must hit the **same** anchor pair. A large degree in the relation alone would not ensure this. We use the randomness remaining after seeing the induced anchor graphs. Importantly, we prove a simultaneous assertion before using the data-dependent partition.

Fix sets $`A_X,A_Y,S_X,S_Y`$ of the specified sizes. For these fixed anchor sets let $`\phi`$ be any prescribed function of the two induced anchor graphs, their vertex labels and independent external random tapes, always returning a bijection. Use a fixed fallback on failure. In $`Y`$, group the anchors by degree **inside** $`A_Y`$. Keeping the induced graph fixed, one may permute all incidences from anchors to nonanchors within each group. This means moving each entire external neighbor list to a new anchor. It preserves simplicity and regularity, and bijects the graphs in the fiber of the internal graph. Thus after an additional independent uniform permutation within each class the pair still has the original law. The bijection $`\phi`$ is unchanged. The relation and good set in $`Y`$ are transported by this permutation since their construction uses only external edges and the fixed pool.

By the [degree concentration estimate](REGULAR-TOOLS.md), for every $`A_Y`$ all but at most $`u/16`$ anchors lie in classes of size at least $`n d^{-3/4}`$ with high probability. We bound the probability of failure for the fixed sets **together with** this class-size property and the two good-set and expansion properties above. These local properties are invariant under the additional permutation. No conditioning on the simultaneous properties for all the other choices is needed.

Fix an initial pair satisfying these local properties and fix the tapes. Equivalently we now test the original two relations using a random map $`\psi`$ obtained by composing $`\phi`$ with the inverse of the additional permutation. Each source anchor is allocated to a fixed target class. Within each class this is a uniform bijection. Take the union $`P`$ of a prescribed half, rounded down, of the source anchors allocated to each large target class. Leave the other halves unexposed. For large $`n`$ both parts have at least $`u/3`$ elements since the number of classes is at most $`d+1=o(u)`$.

Expose $`\psi`$ on $`P`$, and let $`P'`$ consist of its members mapped to good anchors of $`Y`$. Then $`|P'|\ge u/3-Cn/d`$. Apart from fewer than $`h`$ exceptions, every good source anchor in the unexposed halves has at least $`h`$ neighbors in $`P'`$ under $`R_X`$. Otherwise a set of $`h`$ exceptions reaches at most $`h^2=o(n)`$ points of $`P'`$, whereas it must miss at most $`Cn/d`$. These bounds contradict one another for large enough $`d`$. Thus at least $`u/4`$ unexposed anchors qualify.

Select half the qualifying anchors in each class, rounded down, for a total of at least $`u/10`$. For each selected anchor $`x`$, choose $`h`$ of its already exposed neighbors in $`P'`$. Their images are good in $`Y`$, so all but $`Cn/d`$ target anchors would make an agreement for $`x`$. Reveal these selected images one at a time. Each class retains at least a quarter of its original choices. Even conditionally on every previous reveal, the probability of missing an agreement at that step is at most

```math
\frac{Cn/d}{n d^{-3/4}/4}=4C d^{-1/4}.
```

Consequently the probability of failure with the local properties is at most $`(4C d^{-1/4})^{u/10}`$. For sufficiently large $`d`$ depending on $`k`$, this beats the union bound over at most $`16^n`$ choices of the four sets. The local properties themselves hold simultaneously with high probability by the lemmas. This proves availability throughout the greedy procedure, including when the anchor sets depend on the graphs. One can preassign a common independent tape per side to run the anchor algorithm on any specified induced graph. The actual run uses it only on the selected set.

## Polynomial time and a single algorithm

Run trials for every $`10\le k\le\lfloor\log_2 n\rfloor`$ and return the best actual overlap, allowing also the identity. Every fixed accuracy is then eventually included, and it suffices that its own trial succeeds. For small or degenerate parameters skip trials if $`d<3`$, if $`t>n`$ or if a Hamilton subproblem has fewer than three vertices. The integer $`t`$ is the least integer with $`d^{2kt}\ge n^{k+2}`$, computable by integer comparisons.

At each path step enumerate all walks from anchors of length $`t+1`$ with fresh internal vertices and distinct anchor endpoints, using depth-first search and excluding repeats. Record one witness per endpoint pair on each side, then compare tables. The number of walk prefixes per graph is $`O(n d^{t+1})=O(n^{3/2+1/k}d^2)`$, polynomial even on atypical inputs. There are at most $`n`$ steps. The [other procedures](REGULAR-TOOLS.md) have explicit polynomial stopping rules. The resampling loop has at most $`n^2`$ iterations and uses at most $`n`$ blocks per resampling. Each Hamilton search has at most $`n`$ stages, each with at most $`n+1`$ queues processing at most $`n`$ paths apiece. These bounds use a common exponent for every $`k`$. The algorithm is intended to establish an asymptotic guarantee. It need not be competitive at feasible graph sizes.
