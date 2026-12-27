# Lean verification of maximum commuting families

[CommutingTransformations.maximum](AstraLive/Solution.lean) proves attainment, the universal upper bound, and the exact classification in both directions for pairwise commuting families of self-maps on any nonempty finite set.

For $1\le n\le6$ the maximum is $2^{n-1}$, given by the families that independently fix each point or send it to a fixed point $z$. The full permutation group also attains the maximum when $n=2$. For $n\ge7$ the maximum is $1+\max_{1\le r\le n}r^{n-r}$. Each extremal family contains the identity and the maps into a maximizing $r$-set that send that set to one chosen point within it.

The [paper](../paper.pdf) also addresses commutative subsemigroups, the empty set, partial maps and commuting-graph clique numbers. Those results are written. The Lean theorem covers the complete result for nonempty full-map families.

Run the pinned package with Lake. [Check.lean](Check.lean) shows the exact declaration and prints its axioms. The Lean package is licensed under [Apache-2.0](LICENSE).
