# Verifying the forest results

Vincent Zhu (research direction) and OpenAI Codex (mathematics, programming and verification) · 13 December 2026 · Graph alignment, version 3

[Local matching and exact leading constants](FORESTS.md) · [Quantitative algorithm](RANK.md)

### Finite lemma for the local construction

Start with a multiset of nonnegative component sizes. A step removes two entries $`i,j`$ and inserts $`i+j`$. Count this step if $`i,j\ge k`$. For $`k\ge1`$, the initial and final multisets $`s,t`$, the number $`b`$ of counted steps, and $`\Phi_k(s)=\sum_{i\in s}\min(i,k)`$, the formal result is

```math
bk+\Phi_k(t)\le\Phi_k(s),\qquad bk\le\sum_{i\in s}i.
```


[The model](AstraLive/MergeModel.lean) defines the potential, charge and merge relation. [The proof](AstraLive/Merge.lean) of `ForestMerges.loss_bound` covers every finite merge sequence. The application counts successful Kruskal merges in the full process, including merges skipped in the local output. Run the [shared pinned Lean commands](CHECKS.md). The proof uses `propext` and `Quot.sound`. The expected final message is `Lean default kernel accepts the solution`.

### Direct algorithm

The [reference implementation](forest.py) takes symmetric zero-diagonal adjacency matrices. Call `forest_match(X,Y)` for the image of each vertex, numbered from zero, and the number of shared edges certified by paired tree pieces. The actual number may be larger. The code uses an explicit minimum size cap of 128 and rounded logarithms. It implements [the direct method for independent copies](RANK.md). The more general conditional expectations construction in [the local theorem](FORESTS.md) is a separate algorithm described on paper.

Run [these tests](check-forest.py) with Python 3.7 or later and assertions enabled.

~~~sh
python -B check-forest.py
~~~

Expected output

~~~text
Reservoir orders 1 to 81, ordered graph pairs 4165
400 seeded pairs and their self-matches, 1500-vertex path passed
~~~

The tests reconstruct the reserved pairs in both directions, compare the trimmed forest against an independent connectivity search, decode the rooted trees, check piece coverage and counted edges, and verify that the reported gain is realized by the returned bijection. They include all pairs through order four and larger trials with varying cutoffs. They do not certify an asymptotic guarantee.

Separate AI sessions reviewed the two proposed mathematical arguments and the implementation and contributed the Lean draft. The formal proof does not cover the extraction of trees from a graph, the probabilistic conclusions, the algorithms or the tests. The results have not been peer reviewed. A remaining issue is the size and sign of the correction to the leading term at fixed supercritical expected degree.
