# Observations

[Featured results](../README.md) · [Results by subject](../results/README.md) · [Conjectures](../conjectures/README.md) · [Versions](../VERSIONS.md) · [Novelty and prior work](../PRIOR-WORK.md)

These selected computations, examples and partial reductions sit alongside the proofs they support. Each link goes to the original project so the data, attribution and corrections stay together.

## Finite calculations

| Topic | What was checked | Reproduction and limits |
|---|---|---|
| Monotone binary trees | At depth 20 the least dimensions are 27 for weak embeddings and 28 for one-bit embeddings. | [Table and earlier finite cases](../results/monotone-tree/FINITE.md) · [C++ checker](../results/monotone-tree/check.cpp). The table ends at depth 20. |
| Weird numbers | The enumeration for $2^k p q$ with distinct odd primes lists 877,903 examples at $k=23$. | [Method](../results/weird-numbers/COUNTING.md) · [Counts](../results/weird-numbers/counts.csv) · [Code](../results/weird-numbers/Count.cpp). Finite counts do not settle infinitude. |
| Tree reconstruction | The checker compares the global and matched vertex counts for pairs of orders 30 through 50 and enumerates rooted trees through order 12. | [Construction](../results/subtree-polynomials/reconstruction.md) · [Python checker](../results/subtree-polynomials/verify.py). The [Lean counterexample](../results/subtree-polynomials/VERIFICATION.md) covers the pair of order 30. |
| Tree reliability inflections | Exact arithmetic checks the inflection counts for the smaller singly subdivided stars and the 33-vertex counterexample. | [Tables and commands](../results/subtree-polynomials/INFLECTIONS.md#reproducing-the-tables) · [Python checker](../results/subtree-polynomials/check-inflections.py). The threshold applies to this family. |
| Sparse graph alignment | Tests examine all ordered pairs of simple graphs through order four, plus 600 seeded examples for intermediate states. | [Test scope](../results/graph-alignment/CHECKS.md) · [Python checker](../results/graph-alignment/check.py). These tests check implementation details. The asymptotic guarantee relies on a written argument. |

## Partial reductions

| Topic | What remains after the reduction | Evidence |
|---|---|---|
| Unitary perfect numbers | When the exact power of two is $2^{18}$, the search leaves Wall’s example and one unresolved prefix of odd components, 3, 5, 7, 13. | [Partial certificate](../results/unitary-perfect/README.md#a-partial-split-at-exponent-18) · [Split data](../results/unitary-perfect/split.json) · [Verifier](../results/unitary-perfect/verify.py) |
| Prime-generated streams | For finite nonempty sets of primes, the output set must be a subset of the input set. Bounded discrepancy forces equality. | [Written obstruction](../results/stream-extensions/PRIMES.md). Strict inclusion with unbounded discrepancy is unresolved here. |

## December 15 studies

| Study | Scope | Evidence | Novelty |
|---|---|---|---|
| [Complementary columns of magic squares](paired-columns/README.md) | No order-six example in a fixed-pair family with normalized 19-smooth entries. | Finite search · external table | [Screened](../PRIOR-WORK.md#paired-columns) |
| [Shifted Hankel determinants](hankel-shifts/README.md) | For the specified word every shift gives nonzero determinants at orders 1 through 8,192. | Modular computation | [Screened](../PRIOR-WORK.md#shifted-hankel-determinants) |
| [Kimberling’s greedy walk](kimberling-walk/README.md) | The stronger balance test fails at 197,706. No triple of like signs occurs through index 250 million. | Finite computation | [Screened](../PRIOR-WORK.md#greedy-walk) |

## December 16 studies

| Study | Scope | Evidence | Novelty |
|---|---|---|---|
| [Seven-symbol cycle splicing](superperm7/README.md) | A single kernel with budget at most 48 cannot reach length 5904 or less by ordinary six-way splices. | Finite computation | [Screened](../PRIOR-WORK.md#seven-symbol-cycle-splicing) |
