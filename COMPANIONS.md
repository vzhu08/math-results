# Companion results

[Results index](README.md) · [Verification guide](VERIFY.md) · [Versions](VERSIONS.md)

This index links directly to extensions and partial findings. The evidence column applies to the linked claim. Each project’s main note gives the assumptions, sources and remaining questions.

## [Random graph alignment](results/graph-alignment/README.md)

| Result | Evidence |
|---|---|
| [Edit distance at constant average degree and matching forests via local statistics](results/graph-alignment/FORESTS.md) | Written proof and Lean bound for skipped merges |
| [A quadratic algorithm and an expected error bound for independent copies](results/graph-alignment/RANK.md) | Written proof with tested implementation |
| [Sharp surplus and a polynomial algorithm on regular graphs](results/graph-alignment/REGULAR.md) | Written proof, [implementation](results/graph-alignment/regular.py) and [checks](results/graph-alignment/REGULAR-CHECKS.md) |
| [Alignment thresholds across growing regular degrees](results/graph-alignment/REGULAR-RANGE.md) | Written proof |
| [A fixed template capturing half the surplus](results/graph-alignment/REGULAR-TEMPLATE.md) | Written proof |
| [Optimum and number of good alignments in the critical and dense regimes](results/graph-alignment/THRESHOLD.md) | Written proof and Lean trimming inequality |
| [Sharp online limit in the critical window and the dense regime](results/graph-alignment/ONLINE.md) | Written proof with numerical examples |
| [Online performance at sparse power laws and two conditional upper-tail rates](results/graph-alignment/STAIRCASE.md) | Written proof |
| [Canonical graph labeling and expected edit distance](results/graph-alignment/CANONICAL.md) | [Alternative Lean proof of the known finite theorem](results/graph-alignment/LABEL-CHECKS.md) and written asymptotics |
| [Near-maximal loss on nearly identical inputs](results/graph-alignment/WORST.md) | Written proof using a cyclic group action |
| [Sharp gain from choosing a rule or comparing lists](results/graph-alignment/DENSE.md) | Written proof for one comparison and small tilts |
| [Labeling lists at the square-root boundary](results/graph-alignment/LABEL-BOUNDARY.md) | Written proof for all list sizes |
| [Sparse paired lists and nested tree patterns](results/graph-alignment/LABEL-SPARSE.md) | Written proof and [finite checks](results/graph-alignment/check-labels.py) |
| [Agreement gap, sensitivity and a stability obstruction](results/graph-alignment/STABILITY.md) | Written proof |

## [Independent sets in caterpillars and trees](results/independent-set-counts/README.md)

| Result | Evidence |
|---|---|
| [A lower growth exponent of 13/20, already with at most four leaves per spine vertex](results/independent-set-counts/LOWER.md) | Lean |

## [Subtree polynomials and node reliability](results/subtree-polynomials/README.md)

| Result | Evidence |
|---|---|
| [Polynomial differences and prescribed reliability intersections](results/subtree-polynomials/crossings.md) | Lean and written corollaries |
| [The 30-vertex pair, its extensions and exponential decay of reconstruction ratios](results/subtree-polynomials/reconstruction.md) | Lean for the pair, written extensions |

## [Asymmetry in separating words](results/word-separation/README.md)

| Result | Evidence |
|---|---|
| [A stronger lower bound on the exponent using permutation groups](results/word-separation/PERMUTATIONS.md) | Written |
| [The separation ratio for deterministic and nondeterministic automata at fixed length](results/word-separation/LENGTH.md) | Written |
| [A shorter witness to the deterministic reversal gap](results/word-separation/REVERSAL.md) | Written |
| [A single-exponential length threshold for that gap](results/word-separation/GROUPS.md) | Written |

## [Degrees of infinite streams](results/stream-extensions/README.md)

| Result | Evidence |
|---|---|
| [Continuum many minimal covers under rapid gap growth and periodicity hypotheses](results/stream-extensions/COVERS.md) | Written |
| [A necessary inclusion between prime sets and equality under bounded discrepancy](results/stream-extensions/PRIMES.md) | Written |

## [Progression colorings](results/progression-coloring/README.md)

| Result | Evidence |
|---|---|
| [A smaller palette from unequal block radii](results/progression-coloring/ADAPTIVE.md) | Written |
| [Detecting changes with different tests on the two words](results/progression-coloring/SELECTION.md) | Written, Lean for the deterministic implication |
| [A stronger bound on pattern counts in uniform cyclic sets](results/progression-coloring/UNIFORM.md) | Written |
| [Progression-free partitions with small Fourier coefficients and random-scale cube counts](results/progression-coloring/PARTITIONS.md) | Written, Lean for the rank bound |

## [Sums from an additive basis](results/additive-basis/README.md)

| Result | Evidence |
|---|---|
| [Grouping the labels to save a full second factor of log log n](results/additive-basis/GROUPS.md) | Written |

## [A range obstruction for representation functions](results/representation-range/README.md)

| Result | Evidence |
|---|---|
| [A criterion for the enlarged range with a fixed number of summands](results/representation-range/CRITERION.md) | Written |

## [Prescribed representation profiles](results/representation-profiles/README.md)

| Result | Evidence |
|---|---|
| [A quantitative error bound and an inverse theorem using convolution roots](results/representation-profiles/PROFILES.md) | Written |
| [Why the convolution identity must include zero](results/representation-profiles/ORIGIN.md) | Written counterexample to the weaker test |

## [Sums of adjacent products](results/sun-products/README.md)

| Result | Evidence |
|---|---|
| [Sun’s Conjecture 4.8(ii), an explicit range, eventual existence and other choices of last entry](results/sun-products/POWERS.md) | Lean for uniqueness, computation and written proof for existence in the stated ranges |

## [Unitary perfect numbers](results/unitary-perfect/README.md)

| Result | Evidence |
|---|---|
| [Exclusion of a family with two repeated odd prime squares](results/unitary-perfect/R1.md) | Searches and Lean lemmas |
| [An exhaustive search through 10¹⁰⁰](results/unitary-perfect/SIZE.md) | Searches and Lean lemmas |
| [Bounds for repeated prime factors](results/unitary-perfect/SIEVE.md) | Written |
| [A partial certificate at exponent 18 with one unresolved prefix](results/unitary-perfect/README.md#a-partial-split-at-exponent-18) | Finite check |

## [Weird numbers with two odd primes](results/weird-numbers/README.md)

| Result | Evidence |
|---|---|
| [Enumeration through k = 23](results/weird-numbers/COUNTING.md) | C++ and tabulated counts |
| [Sieve bounds for the two-odd-prime family](results/weird-numbers/SIEVE.md) | Written |

## [Finite Pierce expansions](results/pierce-expansions/README.md)

| Result | Evidence |
|---|---|
| [Refinement using curvature, giving the exponent 816/2789 plus epsilon](results/pierce-expansions/CURVATURE.md) | Written |
| [Projected directions, giving the exponent 19/65 plus epsilon](results/pierce-expansions/DIRECTIONS.md) | Written |

## [Derivative sampling at Gauss nodes](results/gauss-sampling/README.md)

| Result | Evidence |
|---|---|
| [The extremal point for higher derivatives and the cases of equality](results/gauss-sampling/HIGHER.md) | Written |
