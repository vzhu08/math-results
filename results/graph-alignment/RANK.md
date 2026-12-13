# A direct quadratic algorithm for graphs of bounded expected degree

**Vincent Zhu** (research direction) and **OpenAI Codex** (algorithm, proof and implementation)

13 December 2026 · Graph alignment, version 3 · Proposed proof

[General theorem](FORESTS.md) · [Implementation](forest.py) · [Checks](MERGES.md)

## Quantitative result

Sample independent types $`U_i`$ from any one probability space. Conditional on the types, the edges of $`X`$ are independent, with probabilities $`\kappa(U_i,U_j)/n`$, where $`\kappa`$ is a fixed measurable symmetric kernel between zero and a constant $`C`$. Let $`Y`$ be an independent copy, including fresh types. For small $`n`$ truncate probabilities at one. Neither the types nor the law are given to the algorithm.

For all large $`n`$ put

```math
L=\log n,\qquad E_n=\frac{n\log L}{L\log\log L}.
```


There is a deterministic $`O(n^2)`$ algorithm on adjacency matrices producing overlap $`Z`$ with

```math
\mathbb E|Z-r(X)|+\mathbb E|M-r(X)|=O_C(E_n),
```


where $`M`$ is optimal and $`r(X)`$ is the spanning forest size. In particular $`\mathbb E(M-Z)=O_C(E_n)`$. For $`G(n,c/n)`$ the same additive error applies on replacing $`r(X)`$ by $`n(1-q+cq^2/2)`$ in these bounds, with $`q`$ as in [the general theorem](FORESTS.md).

The method differs from the proof for a common local limit. We force the intermediate forests to have small diameter using a small reserve of input pairs. A change in one edge can then affect only a short path of decisions. This controls fluctuations of the number of trees of each shape, even as the allowed shapes grow with $`n`$.

## Construction on each graph

The parameters below can be rounded as in [the code](forest.py). Put $`H=\lfloor\log_2 n\rfloor`$, $`m=\lfloor n/(8H)\rfloor`$, $`K=\lfloor H/16\rfloor`$, $`D\sim 10\log L/\log\log L`$, $`s=1+\lfloor(K-1)/D\rfloor`$. Only sufficiently large orders matter. The code imposes fixed lower cutoffs to handle small graphs.

1. Number the vertices from zero. Work modulo the odd integer $`n`$ if $`n`$ is odd, or $`n+1`$ if it is even, omitting the dummy label in the latter case. For vertex $`i`$ reserve the pairs $`\{i-j,i+j\}`$ for $`1\le j\le m`$. Each reservoir is a matching of size $`m`$ or $`m-1`$. Different reservoirs are disjoint as sets of pairs since the sum determines $`2i`$. Mark $`i`$ if at least one of its reserved pairs is an edge.
2. Omit all reserved pairs. Take a spanning forest by Kruskal in lexicographic edge order. In this forest simultaneously erase all edges incident to a vertex of forest degree above $`D`$ or a marked vertex. Denote the remaining forest by $`F`$.
3. Root each component at its smallest label. From the leaves upward, combine a vertex with all pieces still open from its children. As soon as the combined size is at least $`s`$, close this piece and pass nothing upward. Close every remaining piece at a root. Keep only edges within pieces. Each piece has size at most $`1+D(s-1)\le K`$.

Pair as many pieces of the same rooted isomorphism type as possible between the two graphs. Use the rooted isomorphisms and complete the bijection arbitrarily.

One adjacency matrix scan and a union by size implementation suffice in quadratic time. To ensure constant-time component queries on dense inputs, maintain the explicit representative of each vertex, updating precisely the smaller member list on each union. The total update cost is $`O(n\log n)`$. Pieces can be encoded recursively by sorting the child strings and surrounding their concatenation by parentheses. This uses strings of length $`O(K)`$, and sorting the pieces by their strings and pairing children in sorted order is within the time bound. A direct implementation may keep the vertex traversal order together with each code. Storage and time beyond the matrix scan and union stage are $`O(n\,\mathrm{polylog}(n))`$ in the word model, aside from optional matrix scoring.

## Edge losses

The expected number of present reserved pairs is at most $`Cm=O_C(n/L)`$, bounding the initial rank loss in expectation. Conditional on the types the marks are independent of the unreserved edges, and each mark has probability at most $`Cm/n`$. Thus erasing their incident forest edges costs $`O_C(n/L)`$ in expectation since the sum of the forest degrees is at most $`2n`$.

The input degree at any vertex is dominated by $`\operatorname{Bin}(n-1,C/n)`$. Its expected contribution on degrees above $`D`$ is at most $`C(eC/D)^D=O_C(L^{-3})`$ by size bias and the binomial tail bound. So the simultaneous degree trimming costs $`O_C(n/L)`$ in expectation. Closing pieces away from the root deletes at most $`n/s=O(E_n)`$ edges deterministically. It remains to bound the loss from unmatched shapes.

## Diameter from independent edge reservoirs

If $`\bar c=\mathbb E\kappa(U_1,U_2)=0`$ the claim is trivial. Otherwise, for each reservoir the kernel values on its pairs are independent in $`[0,C]`$ with mean $`\bar c`$. By Hoeffding and a union bound, except with probability $`\exp(-\Omega_{\kappa}(n/L))`$, all reservoir sums are at least $`m\bar c/3`$. Given such types, a mark has probability at least

```math
1-\exp(-m\bar c/(3n))\ge c_0/L
```


for some $`c_0>0`$. Conditional on the types and unreserved edges, the distinct marks are independent. In the Kruskal forest each pair of vertices has at most one path. A path of length $`R=\lceil C_0 L^2\rceil`$ survives with probability at most $`(1-c_0/L)^R`$. Take $`C_0`$ large enough depending on the kernel. A union over the endpoint pairs gives

```math
\Pr(\text{some component of }F\text{ has diameter above }R)\le n^{-10}.
```


Constants in this diameter estimate can depend on $`\bar c`$. The fluctuation term below has a strictly smaller power of $`n`$ than $`E_n`$, so the leading big-O constant for the expected error can depend only on $`C`$, for all sufficiently large $`n`$ depending on the fixed kernel.

## Why the shape counts concentrate

For any rooted shape $`T`$ of size at most $`K`$, write $`C_T`$ for its count on one input. We claim

```math
\operatorname{Var}(C_T)=O_\kappa(nD^2(R+1)^2)
```


uniformly in $`T`$. Generate the graph from $`n`$ independent blocks, the $`i`$th containing $`U_i`$ and independent uniform coins for pairs $`\{i,j\}`$ with $`j>i`$. Resample one block and let $`J`$ count changed edges. These are incident to $`i`$. The second moment of $`J`$ is $`O_C(1)`$, since it is bounded by the sum of the old and new degrees at $`i`$.

Here are deterministic bounds on the effects of $`J`$ changes.

* Inserting one unreserved edge into a graph changes at most two edges of its priority spanning forest. If it joins different components it is added. Otherwise it can replace the heaviest edge on its fundamental cycle, by the minimum spanning tree exchange rule for distinct weights. Deletion is the reverse comparison. One changed reserved pair changes at most one mark.
* Erasing the edges at large degrees enlarges a single forest edge difference to at most $`O(D+1)`$ differences. Only the endpoint degrees can cross the cutoff and then only degrees $`D,D+1`$ occur there. Toggling a mark in the degree-trimmed forest affects at most $`D`$ edges. Thus the two forests $`F,F'`$ differ in $`O(DJ)`$ edges.
* When both forests have component diameters at most $`R`$, pass from each to their common subforest by deletions. Tree distances within surviving components are unchanged. A single edge deletion in a rooted tree can change the output count of a fixed shape by at most $`O(R+1)`$. In the component keeping the root only the old ancestor path from the cut can be affected. In the detached component the new root may differ from the old top vertex, but rerooting reverses only the path between them. All subtrees hanging off these paths retain their internal decisions and pass up the same open pieces. Only vertices on the paths can change whether they close a piece or which rooted shape they close, with at most one closure per vertex. This includes a possible final closure at a root.

Consequently $`|\Delta C_T|\le O(DJ(R+1))`$ on this event. On its complement use $`n`$, with probability at most $`2n^{-10}`$ for each resampling. The Efron–Stein inequality gives the claimed bound.

There are at most $`\sum_{i\le K}4^i=O(n^{1/8})`$ possible rooted shapes, by the parenthesis code. With $`C'_T`$ the counts in the other graph, the expected number of vertices in unmatched pieces of the first graph is at most

```math
\sum_T |T|\,\mathbb E|C_T-C'_T|
=O_\kappa(K n^{1/8}\sqrt n D(R+1))=o(n/L).
```


This proves the desired lower bound for the achieved overlap.

The cyclic excess upper bound from [the general proof](FORESTS.md) holds in expectation with error $`O_C(n/L)`$ here. The event of more than $`C_1 n`$ edges in the first graph for sufficiently large $`C_1`$ has exponentially small probability. The simultaneous subgraph bound there also has exponentially small failure probability for a large enough constant. Charge $`n^2`$ on these exceptions. The expected number of short cycles is already $`O_C(\sqrt n)`$, and the long cycle count uses a deterministic bound. Thus $`\mathbb E(M-r(X))_+=O_C(n/L)`$. Together with $`Z\le M`$ and the expected losses this gives both absolute error bounds.

## Ordinary random graphs

For $`G(n,c/n)`$, the number of tree components of size $`j\le L`$ has expectation

```math
\binom nj j^{j-2}(c/n)^{j-1}
(1-c/n)^{j(n-j)+\binom j2-j+1}
=n\frac{j^{j-2} c^{j-1}e^{-cj}}{j!}\left(1+O_c(j^2/n)\right).
```


Use one tree at $`j=1`$. The coefficient of $`n`$ on the right is the probability that the Poisson branching tree has size $`j`$, divided by $`j`$, by the fixed-size local limit or Lagrange inversion. The sum of the approximation errors is $`O_c(L^2)`$. The omitted coefficient tail contributes at most $`n/L`$, and the actual number of components larger than $`L`$ is at most $`n/L`$. The expected number of cyclic components is $`O_c(n/L)`$ as above. Hence $`\mathbb E r(X)=n(1-q+cq^2/2)+O_c(n/L)`$. Changing one edge changes rank by at most one, and each resampled edge differs with probability at most $`2c/n`$. Efron–Stein gives variance $`O_c(n)`$. This proves the stated replacement in absolute mean.
