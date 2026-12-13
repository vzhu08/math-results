# Matching spanning forests by local statistics

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and algorithm)

13 December 2026 · Graph alignment, version 3 · Proposed proof

[Quantitative algorithm for independent copies](RANK.md) · [Verification](MERGES.md) · [Other densities](README.md)

## Main consequences

For a finite simple graph $`X`$ put $`r(X)=|V(X)|-\#\{\text{components of }X\}`$, including isolated vertices. This is the maximum number of edges in a spanning forest. For two graphs on $`n`$ vertices let $`M`$ be their maximum edge overlap under a bijection. Their edge edit distance up to relabeling is $`|E(X)|+|E(Y)|-2M`$. Throughout, a spanning forest is an acyclic subgraph on the full vertex set. It may have more components than the input.

**Constant expected degree.** If $`X,Y`$ are independent $`G(n,c/n)`$ with fixed $`c>0`$, let $`q`$ be the smallest solution in $`[0,1]`$ of $`q=e^{-c(1-q)}`$. Then in probability and in mean,

```math
\frac{M}{n}\to 1-q+\frac c2 q^2,\qquad
\frac{d_{\rm edit}}n \to c-2+2q-cq^2.
```


For $`c\le1`$ this gives $`M/n\to c/2`$ and edit distance $`o_{\mathbb P}(n)`$. For $`c>1`$ it gives the leading constant in the linear separation of [Bollobás and Riordan, v3, Theorem 2.4](https://arxiv.org/pdf/0812.2656v3#page=8). We use the unnormalized distance. Their argument already contains the excess-edge obstruction for a giant component. [Du, Gong and Huang, v2, p. 6](https://arxiv.org/pdf/2307.06590v2#page=6) discuss the problem of the precise constant and algorithms below logarithmic expected degree. Here the leading constant is achievable in deterministic quadratic time. The [quantitative proof](RANK.md) gives an explicit error and a direct implementation for identically distributed graphs.

**Local matching theorem.** Suppose two sequences $`X_n,Y_n`$ of $`n`$-vertex graphs have the same local weak limit, supported on locally finite rooted graphs. This means that the distributions of the rooted balls at a uniformly chosen vertex converge to the same law for each fixed radius. Then the graphs contain isomorphic spanning forests with

```math
r(X_n)-o(n)=r(Y_n)-o(n)
```


edges, in the sense that the two rank deficits are both $`o(n)`$. A single deterministic algorithm, given only the two adjacency matrices, finds such forests and a bijection in $`O(n^2)`$ word operations. There is no bound on maximum or average degree in this assertion. The assertion extends to empirical ball distributions converging in probability to the same deterministic law, with deficits $`o_{\mathbb P}(n)`$.

**A matching upper bound.** If one input has $`O(n)`$ edges with high probability and the other, independently, has conditionally independent edges of probabilities at most $`C/n`$ given latent variables, then with high probability

```math
M\le\min(r(X_n),r(Y_n))+O_C(n/\log n),
```


where the constant can also depend on the linear edge bound. Thus for such pairs with a common local limit the forest algorithm achieves the first-order optimum even if the two laws are different.

The result concerns independent sampling in the random application. It does not assert that different models agree under an optimal coupling of the two graphs. The approximation is additive in units of $`n`$.

## Why a forest can be matched

A bounded-degree family is called hyperfinite if deleting arbitrarily few edges per vertex suffices to leave components of uniformly bounded size. The connection between hyperfiniteness, local statistics and edit distance is classical, see [Elek, *Finite graphs and amenability*](https://arxiv.org/abs/1204.0449). The input graphs here can be expanders. We extract an almost full forest using a local edge rule, then give the partition and deterministic matching arguments directly.

**Trimming degrees.** Isolate every vertex of degree greater than $`D`$, deleting all its incident edges. The loss in rank is at most the number of vertices at distance at most one from such vertices. Indeed all the removed edges of a spanning forest lie within this vertex set. Membership is decided by a radius-two ball. For a common locally finite limit this proportion can be made arbitrarily small by fixing $`D`$ large. Any fixed-radius ball in the trimmed graph is determined by a ball one step larger in the original graph, so the trimmed sequences still have matching local statistics. For the next steps hold $`D\ge2`$ fixed.

**A local version of Kruskal's algorithm.** Give the edges a total priority order. Keep the successful Kruskal edges except when both components being merged already have size at least $`k`$. Always use sizes from the full process, including all skipped merges. At most $`n/k`$ successful merges are skipped. In fact the potential

```math
\sum_{\text{current components }C}\min(k,|C|)
```


starts at $`n`$, cannot increase, and drops by $`k`$ on each skipped merge. A [formal lemma](MERGES.md) covers this potential argument.

For each edge the rule can be evaluated by exploring from its two ends along earlier edges, stopping each search upon discovering $`k`$ vertices. If both reach that count, reject. Otherwise the smaller component is known exactly and we can check whether it contains the other endpoint. This works because the components at any stage of Kruskal agree with those of all edges processed so far. The decision needs only a fixed neighborhood.

For a finite random rule, assign independent uniform priorities from $`[m]`$. Reject any edge with a tie anywhere among priorities in its radius-$`(k+2)`$ neighborhood (take all edges induced by vertices that close to either end). On the other edges the decision agrees with the rule in any total order refining the priorities. Thus the output is a forest. The expected extra loss is at most $`C(D,k)n/m`$ by a union bound. We can make it arbitrarily small per vertex.

**Fragmenting a forest locally.** Preassign an independent deletion mark of probability $`1/h`$ to every edge of the degree-trimmed graph, independent of all priorities. Delete each retained edge with such a mark, $`h\ge2`$. Write $`z=1-1/h`$. In every forest of maximum degree $`D`$, the expected fraction of vertices from which a surviving simple path of length $`R+S`$ starts is at most

```math
z^R + (1+D+\cdots+D^R)z^S.
```


For the count, root each original tree arbitrarily. Such a path either starts with $`R`$ steps toward the root, or after fewer than $`R`$ upward steps it descends for at least $`S`$ steps. In the second case specify the vertex after exactly $`S`$ descending steps. Its ancestor $`S`$ steps higher is the turn, leaving at most $`1+D+\cdots+D^R`$ possibilities for the starting vertex. The $`S`$ edges must survive. Sum the probabilities and divide by $`n`$.

Discard the edges in all resulting components of size above $`K=1+D+\cdots+D^{R+S}`$. Every vertex there starts such a path. The additional expected edge loss per vertex is bounded by the displayed expression. Choose $`k,h`$ large, then $`m`$ large, then $`R`$ large and finally $`S`$ large. The expected deficit from the rank of the trimmed graph can thus be made at most $`\epsilon n`$ for any fixed $`\epsilon>0`$. The entire output consists of trees of bounded size. Each vertex's tree type is determined by a fixed ball and its marks, since exploration stops once size exceeds $`K`$.

**Matching counts.** For each possible unrooted tree type $`T`$ let $`C_T`$ count the components of that type. It is a sum of local contributions, $`1/|T|`$ at a vertex in that type and zero elsewhere. Expectations per vertex are bounded functions of unmarked rooted balls, so the two expected profiles differ by $`o(n)`$ in each coordinate. Conditional on either input the variance of each $`C_T`$ is $`O(n)`$ since each contribution shares random marks with only boundedly many others. Constants here and below can depend on all fixed trial parameters.

It suffices to realize every count within $`O(\sqrt n)`$ of its expectation. The number of retained edges is $`\sum_T (|T|-1)C_T`$, so the expected lower bound then holds up to $`O(\sqrt n)`$. Pair as many trees of each type as possible by isomorphisms and isolate any leftover vertices in both forests. The extra loss is $`o(n)`$. Isolated vertices can be paired arbitrarily.

## Determinism and time

Realize the count bounds separately on each input by conditional expectations. Minimize the conditional expectation of

```math
\sum_T(C_T-\mathbb E C_T)^2
```


one mark at a time, keeping the original unconditional means as targets. The starting value in expectation is $`O(n)`$ and at each step a choice no worse than the current expectation exists. All coins have finite alphabets. The method only uses the input graph and the fixed parameters.

Here are implementation details for the time bound. Store adjacency lists once. For fixed parameters the trimmed graph is built in $`O(n)`$ added work by reading only the lists of vertices of degree at most $`D`$ and checking neighbor degrees. Every conditional expectation of an individual local contribution or of a pair with intersecting mark neighborhoods can be computed by finite enumeration in constant time. Maintain the sums of conditional means and the sums of conditional covariances for each type. Disjoint mark sets stay independent when a specified list of marks is fixed. The conditional second moment around the target is the sum of the covariances, including diagonal terms, plus the squared difference of means. A change of one mark affects only boundedly many stored terms. These operations can use exact rational numbers with a common denominator bounded in terms of the fixed parameters alone. The numerators have $`O(\log n)`$ bits for each fixed trial. This gives $`O(n)`$ work per fixed trial, including matching by a bounded table of tree types. Even using bit operations for these sums only costs $`O(n\,\mathrm{polylog}(n))`$ for each fixed trial.

For example, the decision for a vertex can use the ball of radius $`K+k+6`$ in the trimmed graph. Testing a component up to size $`K+1`$ visits vertices at distance at most $`K`$ and inspects incident edges, each needing at most another $`k+3`$ steps for priority tests. Use all the induced edge marks of the ball as its dependence set. Make incidence lists from marks to vertices and from vertices to all intersecting sets. If $`B`$ bounds the number of edges in such a ball, $`K!(mh)^B`$ clears the denominators of the conditional means, and its square clears those of the joint moments. The finite alphabet tests can be implemented by assigning both marks of an edge together.

For a universal algorithm enumerate the integer tuples $`(D,k,h,m,R,S)`$ in increasing sum with deterministic tie breaking. Give trial $`i\ge1`$ at most $`\lfloor n^2/2^i\rfloor`$ steps, including construction of all its tables and all large-integer operations. Stop at the first zero allowance. The storage and simulation may use arrays with initially empty entries, and oversized computations can be interrupted at the budget. Use the largest completed forest matching with the empty one as fallback. For each fixed tuple this budget eventually suffices. The list construction, capped trials and input conversion cost $`O(n^2)`$ altogether. Taking a suitable fixed tuple for each positive tolerance proves the claim. This universal bound has very large constants. The [direct algorithm](RANK.md) avoids the finite tables for independent copies of a common model.

## Why excess edges cannot improve the leading term

Condition on the first input with at most $`C_0 n`$ edges. For each of its at most $`2^{C_0 n}`$ edge subsets with $`j`$ incident vertices and $`s`$ edges, the probability it embeds in the other graph is at most $`n^j(C/n)^s`$. Thus with high probability **every** common subgraph on its incident vertices has $`s-j\le C_1 n/\log n`$ for some sufficiently large $`C_1`$. This is the counting argument behind [Bollobás and Riordan, Theorem 2.4](https://arxiv.org/pdf/0812.2656v3#page=8) applied simultaneously to all subgraphs.

Apply this bound to the union of the cyclic components of a maximizing common graph, leaving its tree components aside. The number of cyclic components is $`O(n/\log n)`$ with high probability. Indeed the independent sparse input has expected number of simple cycles of length at most $`\delta\log n`$ bounded by $`\sum_{j\le\delta\log n}C^j=O(\sqrt n)`$ for small fixed $`\delta>0`$. Longer vertex-disjoint cycles number at most $`n/(\delta\log n)`$. The number of edges beyond a spanning forest of the common graph is exactly $`s-j`$ on this cyclic union plus its component count. This proves the upper bound, since the common forest fits into either graph.

## Evaluating the limit

The component count divided by $`n`$ equals the vertex average of the reciprocal component size. Truncating this reciprocal to zero for sizes above $`b`$ costs at most $`1/b`$ and is a local statistic. Thus the normalized rank tends to $`1-\mathbb E(1/|\mathcal C_o|)`$ in the local limit, with $`1/\infty=0`$.

For independent copies of $`G(n,c/n)`$ the common local limit is the Poisson($`c`$) branching tree. More generally take a finite set of types with probabilities $`\mu_i`$ and an independent type at each vertex. Conditional on them use independent edges of probability $`\kappa_{ij}/n`$ for a fixed nonnegative symmetric matrix. The empirical limit is the multitype branching tree with independent Poisson counts of means $`\kappa_{ij}\mu_j`$ from type $`i`$, forgetting all types. This follows from the one- and two-root couplings of [Bollobás, Janson and Riordan, Lemmas 11.4–11.5](https://arxiv.org/pdf/math/0504589#page=74). For a fixed ball type the first coupling gives the expectation and the second makes the variance vanish. The linear edge bound holds by domination by an ordinary sparse random graph.

In particular, **any two finite-type models with every weighted row sum equal to the same $`c`$** give the same untyped Poisson tree. They have the same displayed limits under independent sampling. Both edge counts divided by $`n`$ tend to $`c/2`$ by conditioning on the type counts. Uniform integrability for the overlap and distance follows from the bounded second moments of the normalized edge counts.

Finally let $`F(s)=\mathbb E[s^{|\mathcal C_o|}\mathbf1_{\{|\mathcal C_o|<\infty\}}]`$ for the Poisson tree. Branching gives $`F=s e^{c(F-1)}`$ and $`F(1)=q`$ by extinction iteration from zero. Changing variables $`u=F(s)`$ gives

```math
\mathbb E\frac1{|\mathcal C_o|}
=\int_0^1 F(s)\frac{ds}{s}
=\int_0^q(1-cu)\,du=q-\frac c2q^2.
```


The substitution is on $`0<s<1`$, so a zero derivative of the inverse at an endpoint is harmless. This proves the formulas.
