# Regular graph estimates and the Hamilton procedure

**Vincent Zhu** (research direction) and **OpenAI Codex** (algorithm and proof)

13 December 2026 · Graph alignment, version 6 · Proposed proof

These are the tools used in [the regular alignment theorem](REGULAR.md). Write $`G`$ for a uniform simple $`d`$-regular graph on $`n`$ labeled vertices, with $`nd`$ even. We assume $`\log d=o(\log n)`$ throughout. For each fixed choice of the constant parameters in a lemma take $`d`$ above a sufficiently large constant depending on them. This allows a large fixed degree as well as one tending to infinity.

## Elementary probability estimates

**Forced edges.** For any $`j\le dn/8`$ distinct prescribed edges, their probability of simultaneous presence is at most $`(2d/n)^j`$. Condition on the preceding prescribed edges $`F`$, assuming positive probability. From a graph containing the next edge $`uv`$, choose an oriented edge $`xy`$ outside $`F`$ and replace $`uv,xy`$ by $`ux,vy`$, requiring four distinct vertices and new edges previously absent. At least $`nd-2|F|-O(d^2)\ge nd/2`$ choices work, since edges with a prohibited endpoint or with first or second endpoint in a specified neighborhood exclude only $`O(d^2)`$ possibilities. From a graph missing $`uv`$ there are at most $`d^2`$ reverse choices. Double counting and multiplication prove the claim.

For some exponential estimates use a uniform pairing of $`nd`$ labeled half-edges, $`d`$ per vertex. Conditioning on simplicity gives the uniform law. The conditioning costs at most $`\exp(o(n))`$. Here are details to avoid any required uniform enumeration formula. The expected number of loops plus unordered pairs of parallel nonloop edges is $`O(d^2)`$, by summing probabilities $`1/(nd-1)`$ and $`1/((nd-1)(nd-3))`$ for prescribed pairs and pairs of pairs. With probability at least $`1/2`$ there are at most $`C d^2`$ defects. For each defective pair with endpoints $`u,v`$ (possibly equal), switch with a clean nonloop edge $`xy`$ having both endpoints outside $`u,v`$ and their neighborhoods. Such an edge exists since $`O(d^2)`$ pairs are forbidden and $`d=o(n)`$. Replacing by $`ux,vy`$ removes at least one defect and creates none. The number of pairings within $`C d^2`$ switches of a fixed pairing is at most $`(nd)^{O(d^2)}`$, whose log is $`o(n)`$. This yields the claimed lower bound on simplicity probability.

We will count incidences from $`U`$ into $`F`$ in a pairing, allowing the sets to overlap. Count an oriented incidence for each half-edge at $`U`$ paired into $`F`$. The mean is

```math
\frac{d^2|U||F|-d|U\cap F|}{nd-1}.
```

The probability of deviation at least $`z`$ from the mean is at most $`2\exp(-z^2/(32d|U|))`$ for $`U`$ nonempty. Expose only partners of unpaired half-edges at $`U`$, in a fixed order. Two possible next partners have completions coupled by a single switch, changing the count by at most four. Apply the bounded-increment martingale inequality, padding to $`d|U|`$ steps. The same argument for the number of pairs in a specified collection of allowed half-edge pairs uses at most $`nd`$ steps and changes the count by at most two.

## Three uniform properties

**Large sets.** Fix $`c>0`$. With high probability for every set $`F`$ of size at least $`cn`$, all but at most $`C_c n/d`$ vertices have at least $`cd/2`$ neighbors in $`F`$. Otherwise take $`U`$ consisting of $`\lceil C_c n/d\rceil`$ exceptions. In the pairing, the deficit in the incidence count is at least $`cd|U|/3`$ for large $`n`$. Its probability is at most $`2\exp(-c^2d|U|/288)`$. Choose $`C_c`$ large enough for the $`4^n`$ choices and simplicity conditioning. In particular any two disjoint sets of a prescribed positive linear size have an edge between them for sufficiently large $`d`$.

**Internal degrees.** For any fixed $`k\ge10`$ and $`u=\lfloor n/k\rfloor`$, with high probability for every set $`A`$ of size $`u`$, all but $`u/16`$ vertices of $`A`$ belong to internal-degree classes in $`A`$ of size at least $`n d^{-3/4}`$. First, at most $`u/32`$ vertices can have degree into $`A`$ differing from $`du/n`$ by more than $`d^{2/3}`$. Otherwise take a set $`U`$ of at least $`u/64`$ with the same direction of deviation. The total differs from its mean by at least $`|U|d^{2/3}/2`$, giving probability at most $`2\exp(-|U|d^{1/3}/128)`$ before the union bound and conditioning. This beats $`4^n`$ choices for large enough $`d`$. At most $`2d^{2/3}+2`$ degree values remain, so their small classes account for at most $`(2d^{2/3}+2)nd^{-3/4}\le u/32`$ vertices.

**Small sets.** Fix $`0<\rho<1`$. There exist $`\lambda,\gamma>0`$ such that with high probability, for all $`F,U`$ with $`1\le j=|U|\le\gamma n/d`$ and every vertex of $`U`$ having at least $`\rho d`$ neighbors in $`F`$,

```math
|\Gamma_G(U)\cap F|\ge\lambda d j,
```

where $`\Gamma`$ is the union of neighbor sets. To see this, if the conclusion fails, put all these neighbors in a set of size $`b=\lfloor\lambda d j\rfloor`$. At least $`l=\lceil \rho d j/2\rceil`$ distinct graph edges go between the two sets, allowing double incidence. The forced-edge estimate gives the union bound

```math
\binom nj\binom nb\binom{jb}l(2d/n)^l
\le (en/j)^j(en/b)^b(4eb/(\rho n))^l .
```

The condition on $`l`$ for the forced-edge estimate holds for large $`n`$. For clarity, choose $`\lambda=\rho/100`$ and let $`x=n/(dj)`$. The log of the right side divided by $`dj`$ is at most

```math
\frac{\log(edx)}d+\lambda\log(ex/\lambda)+\frac{\rho}{2}\log\left(\frac{4e\lambda}{\rho x}\right)
\le -\frac{\rho}{4}\log x
```

for $`d`$ and $`x\ge1/\gamma`$ sufficiently large. Here $`b\log(en/b)`$ is increasing up to $`n`$. The sum over $`j`$ tends to zero. Up to $`\sqrt n`$ use $`\log x\ge(\log n)/3`$ eventually, and above it use $`\log x\ge1`$.

## Partition by resampling

This procedure works on any simple $`d`$-regular graph in the stated range. Split the vertices into $`\lfloor n/k\rfloor`$ blocks, each of size between $`k`$ and $`2k`$. In each independently choose an ordered pair of distinct vertices uniformly, one for $`A`$ and one for $`B`$. For any vertex, its count of neighbors in $`A`$ is a sum of independent indicators over blocks with mean at least $`d/(2k)`$, and the same holds for $`B`$. A bad event that one of its two counts falls below $`d/(4k)`$ has probability at most $`2e^{-d/(16k)}`$ by Chernoff. Its variables occur in at most $`2kd^2`$ other events since it uses at most $`d`$ blocks.

Resample every block involved in the first currently bad event until none remain. For $`D=2kd^2`$, the event probability is at most $`x(1-x)^D`$ for $`x=1/(D+1)`$ at all sufficiently large $`d`$. [Moser and Tardos, Theorem 1.2](https://arxiv.org/pdf/0903.0544#page=3) give expected total resamplings at most $`nx/(1-x)`$. If a bad event persists after $`n^2`$ resamplings, stop with failure. Markov's inequality makes this failure probability $`o(1)`$.

## Hamilton cycles on a selected induced graph

**Lemma.** Fix $`0<\rho<1`$. A nonempty subset $`W`$ with $`G[W]`$ of minimum degree at least $`\rho d`$ may be chosen arbitrarily after seeing $`G`$, including by a randomized procedure. With high probability a polynomial-time algorithm using only $`G[W]`$ and fresh independent random bits finds a Hamilton cycle there. More precisely, the probability that the degree condition holds and the algorithm fails is $`o(1)`$ uniformly over selection procedures. There is no need to know $`\rho`$ in the algorithm.

We give the details since adaptively chosen vertex sets are important. We use the classical sparse expander and rotation argument, as in [Krivelevich's survey on Hamiltonicity](https://arxiv.org/abs/1507.00205). The constants in the proof may depend on $`\rho`$.

### A sparse expander on the remaining vertices

Set $`K=32`$. Each vertex in $`W`$ independently chooses $`K`$ distinct neighbors uniformly in $`G[W]`$. Keep the undirected union $`R`$ of the chosen edges. If a degree is below $`K`$, take all its available neighbors. This case cannot arise under the assumed minimum degree for sufficiently large $`d`$. With high probability on the degree condition,

```math
|\Gamma_R(S)\setminus S|>2|S|\qquad(1\le |S|\le a n)
```

for a sufficiently small fixed $`a=a(\rho)>0`$.

Indeed if this fails at size $`j`$, all the choices from $`S`$ point into a set $`T`$ of size $`3j`$ containing $`S`$, allowing padding in the ambient vertex set. At least $`l=Kj/2`$ distinct edges from $`S`$ to $`T`$ have been chosen. For a specified set of $`l`$ such edges the probability they are present and chosen is bounded by

```math
(2d/n)^l\, 2^l(K/(\rho d))^l .
```

The first factor is for the full random graph. Conditional on that graph and the selected set satisfying the degree bound, specify an orientation for each required choice, then use sampling without replacement at each vertex. If the selection does not permit the required edges, the probability is zero. This estimate is for the joint event and does not require any independence of the selected set from $`G`$.

Summing over $`T,S`$ and the $`l`$ edges gives at most

```math
\binom n{3j}2^{3j}\binom{3j^2}l (4K/(\rho n))^l
\le(2en/j)^{3j}(24ej/(\rho n))^{Kj/2}.
```

For small enough $`a`$ this is at most $`(j/n)^{2j}`$ for $`j\le an`$, which sums to $`o(1)`$. Every component therefore has more than $`an`$ vertices. The large-set estimate permits connecting the components by adding fewer than $`n`$ edges from $`G[W]`$. Find these by direct inspection or abort if impossible. Expansion persists.

### A rotation search with a fixed choice of records

Start with a path on at least three vertices of this connected graph $`R`$. For an ordered path $`P`$ keep its first vertex fixed. Maintain a queue of possible last vertices, recording just one path per such vertex, starting with $`P`$. Scan all neighbors in $`R`$ of each recorded endpoint using its recorded path. A neighbor outside the path extends it. An edge to the start closes a cycle. In this latter case either return the spanning cycle or use connectivity to break the cycle at a vertex with an edge out and obtain a longer path. Otherwise, at a neighbor in the interior rotate the path by joining the last vertex to that neighbor and reversing the suffix after the neighbor. The old successor of the neighbor is the new endpoint. Enqueue if new. A rotation at the immediate predecessor changes nothing. Use fixed deterministic orders throughout.

If neither extension nor closure occurred, the endpoint set $`S`$ has size greater than $`an`$. In fact its external neighbors lie among the immediate predecessors and successors of $`S`$ along the original $`P`$. To check this, an original path edge ever broken on the way to a recorded path has an endpoint in $`S`$, namely the new endpoint when it was broken. If an external neighbor is outside the predecessor and successor sets, both its original incident path edges must therefore remain in the recorded path exposing this adjacency. The start is excluded by the closure check, and the original last vertex belongs to $`S`$. Rotating at this neighbor puts one of its original path neighbors in $`S`$, a contradiction. The expansion bound gives the desired size.

For every $`x\in S`$ reverse its recorded path and do the same search with $`x`$ fixed. Unless some search extends or closes, this yields more than $`an`$ possible opposite endpoints per $`x`$. These searches depend only on $`R,W,P`$. We now have a set $`D`$ of at least $`a^2n^2/2`$ unordered endpoint pairs, all nonedges of $`R`$. Each pair closes a path on the same vertex set as $`P`$. Test them against $`G[W]`$. Add any one present edge to $`R`$ and close or extend as before. If none exists report failure. Restart on each longer path. There are at most $`n`$ such stages, and throughout $`R`$ has at most $`(K+2)n`$ edges. All searches, cycle breaks and updates take polynomial time, even if an expansion property fails. If the assumed search sizes are unavailable, the procedure can simply test all pairs produced and abort if none works.

### Why a closing edge is always available

With high probability simultaneously for every such $`W,R,P`$ with $`R\subseteq G`$, any produced set $`D`$ of this size meets $`G`$. This includes starting paths that depend on all edges of $`G`$.

Fix $`W,R,P`$, and put $`j=|E(R)|\le (K+2)n`$. In the pairing model prescribe half-edges realizing $`R`$. Summed over possible choices, the probabilities of realizing these pairs are at most

```math
d^{2j}(nd-2j)^{-j}\le (2d/n)^j
```

for large enough $`d`$. Conditional on any one consistent prescription the remaining pairing is uniform. Of the original $`d^2|D|`$ candidate pairs of half-edges for $`D`$, at most $`2jnd`$ have been lost. Thus at least $`a^2n^2d^2/4`$ remain for sufficiently large $`d`$. The expected count in the rest of the pairing is at least $`a^2nd/4`$. The bounded-increment estimate gives probability at most $`\exp(-c_a nd)`$ of no pair, with fixed $`c_a>0`$.

Sum over at most $`2^n`$ sets $`W`$, all edge sets $`R`$ of each size, and at most $`2^{j+1}`$ ordered paths in $`R`$, since their edge sets determine them up to reversal. The factor before $`\exp(-c_a nd)`$ is at most

```math
2^{n+1}\sum_{j\le(K+2)n}\binom{\binom n2}j(4d/n)^j
=\exp(O_K(n\log d)).
```

This uses $`\binom Nj\le(eN/j)^j`$ and the maximum for this upper bound on the indicated range at the largest $`j`$ for large $`d`$. Thus the union bound survives simplicity conditioning. This proves the lemma.

For all randomized choices in these procedures one may use independent random bits with a cap of $`n`$ rejection attempts per uniform integer draw, using the least bit count that covers its range. A draw then fails with probability at most $`2^{-n}`$. Abort the trial on failure. This adds negligible error and gives a polynomial worst-case bit bound.
