# Finding and deleting anchored paths

Vincent Zhu (research direction) and OpenAI Codex (algorithm and implementation) · 13 December 2026 · Version 1

This is the deterministic algorithm for [the sparse matching theorem](README.md). It receives two adjacency matrices. Keep the best actual overlap found, with the identity as fallback. Break ties in a fixed order. Use separate trials starting from scratch. Complete a partial matching by pairing unused vertices in increasing order.

For $`n\ge2`$ put $`H=\lceil\log_2 n\rceil`$, $`B=\max(2,\lceil\log_2 H\rceil)`$. The case $`n=1`$ is immediate. Discard trials that need empty pools. The following loops have no parameters depending on $`p`$.

### Paths without anchors

For each $`2\le t\le B`$, use equal layers in each graph. Greedily form maximal matchings between consecutive layers by scanning the possible edges. Follow paths from the first layer to the last, pair as many complete paths as possible, and finish the bijection. This takes $`O(n^2)`$ per trial.

### One fresh pair at a time

For each $`2\le h\le B`$, first identify the first $`\lfloor n/h\rfloor`$ vertices in both graphs. For each such anchor, enumerate the Cartesian product of its two fresh neighborhoods and increment one counter per pair. Either neighborhood can be empty. Use buckets indexed by weight from 0 to $`n`$ to process the pairs in descending order, matching any two still free.

The setup, bucket scan and scoring take $`O(n^2)`$ time. Cap the number of counter increments in this trial at

```math
\lfloor n^2 H/2^h\rfloor .
```


Abandon the trial on exceeding the cap. The expected number before capping is at most $`n^3p^2=o(n^2 H)`$. Thus for every fixed $`h`$ the trial finishes within its cap with probability tending to one. The sum of all these caps is at most $`n^2 H`$.

### Paths with anchors

Try all $`2\le h,t\le B`$ and all slopes $`x=u/v`$ for integers $`1\le v\le t`$, $`1\le u\le Bv`$. Use the pools and leaf counts of the [interior construction](README.md). This finite menu includes the required **counts** for every sufficiently large $`n`$ along an interior subsequence. Indeed for any real $`0<x\le B`$, replace $`x`$ by

```math
\min_{1\le i\le t}\lceil i x\rceil/i.
```


This can only increase the slope and cannot increase any of the first $`t`$ ceilings. The denominator is at most $`t`$.

Make a node at layer $`i`$ for each pair of vertices in the corresponding fresh pools. It is eligible when it has a common neighbor in each of its $`r_i`$ designated anchor pools. For one anchor pool at a time enumerate fresh neighbor pairs as above and mark them. A missing mark disqualifies the pair. Anchors can be reused by different paths, so eligibility never needs to be recomputed.

A transition from one layer to the next requires adjacency in both graphs. Store the forward neighborhood lists and skip empty products in constant time. A path through eligible nodes represents a valid witness, since the fresh pools and anchor pools are disjoint and different positions use different pools. Build just the reachable part of this directed layered graph.

1. Mark every eligible first-layer node reachable.
2. At each reachable node before the last layer, enumerate the product of the two neighborhoods in the next layer. For every eligible successor, store the transition in both directions and mark the successor reachable. Process each reachable node once, regardless of its number of predecessors.
3. Choose a reachable last-layer node and recover a path by tracing live predecessors. Match its pairs, then delete every node using any of the chosen vertices.
4. Whenever a node dies, decrement the live predecessor counts of its live successors. Recursively delete any node past the first layer that loses its last predecessor. Repeat from step 3 while possible.

After propagation a node is live exactly when it ends an allowed prefix. This follows by induction on the layers, since deletion can never create a new prefix. To implement deletions, scan the row and column of each chosen pair. Each row and column is scanned at most once. A queue processes each death once. The list of predecessors of a chosen node need only be searched once because that node itself is then deleted. A cursor that skips dead nodes suffices at the last layer.

**Work bound.** Cap the total number of neighbor pairs examined in the marking and transition products at $`n^2B^2`$ per trial. This counts attempts before checking eligibility, including failed attempts. Pool setup, storing forward neighborhoods, initializing marks, and all other array scans cost $`O(n^2 B^2)`$ per trial since $`R_t\le B^2`$. Every stored transition costs constant work at creation and a bounded number of subsequent inspections. All counters and addresses fit in $`O(\log n)`$ bits. There are $`O(B^5)`$ trials. The total work is

```math
O(n^2(B^7+H))=O(n^2\log n).
```


**Why the required trial finishes.** Fix $`h,t`$ in the interior case. Anchor marking has expected product count at most $`n^3p^2=o(n^2)`$. For the transition out of layer $`i`$, charge each attempt to a witnessing prefix followed by one more pair of edges. For an upper bound count every prefix with all its choices of anchor witnesses, ignoring eligibility at layer $`i+1`$. All required edges within each such tuple are distinct in each input. Thus the expected number of attempts at this layer is bounded by

```math
n^{2(i+1)+R_i}p^{2(i+R_i)}
=n^2\exp\big(\beta(i x_n-R_i)L\big)
\le n^2 B.
```


The last step uses $`R_i\ge i(x_n-\log B/(t L))`$ for the selected counts. Markov's inequality and fixed $`t`$ now show that the cap is exceeded with probability $`o(1)`$. This estimate concerns the initial construction. Subsequent updates use the stored transitions and never enumerate products again.

See [match.py](match.py) for an implementation and [the verification report](CHECKS.md) for the finite tests and the precise scope of the formal result.
