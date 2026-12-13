# Checking the results

[Featured results](README.md) · [Results by subject](results/README.md) · [Conjectures](conjectures/README.md) · [Observations](observations/README.md) · [Version history](VERSIONS.md) · [Novelty and prior work](PRIOR-WORK.md)

The [finite-prime test](results/totient-tangents/README.md) is a written rederivation. The [Hankel note](results/hankel-folding/README.md) distinguishes the regular and variable cases. From its directory, run `python3 -B check.py` with Python 3.9 or later to test 543,744 shifted determinants. Both notes state their prior work.

Each new Lean project has its own directory under `results/`. Open the note’s verification link for the exact exported theorem names. With [elan](https://github.com/leanprover/elan) installed, run the following in the selected project directory. Littlewood additionally needs `python3 fetch.py` first to retrieve and hash-check its credited upstream sources.

```sh
lake exe cache get
sh check-lean.sh
```

The script builds with the project's pinned toolchain, exports the designated proofs and checks them with the default Lean kernel. The expected message is `Lean default kernel accepts the solution`. Each verification page separates formal statements from any written corollaries. For a previously published project, use the original instructions below.

Python checkers use the standard library. Run them from the directory containing the relevant note with assertions enabled. The weird-number enumeration uses a C++17 compiler. The unitary perfect number searches require the accompanying prime certificates and factor hints. Numerical examples can check a formula at a cutoff without establishing it for every input.

## Sums of adjacent products

[The Lean theorems](results/sun-products/VERIFICATION.md) give the score bounds and uniqueness when the last entry is the maximum. The [spectrum proof](results/sun-products/README.md) and [application of Ridout’s theorem](results/sun-products/POWERS.md) are written. From the project directory, run `python -B check.py --limit 15` for the induction bases and the million-exponent check.

## Random graph alignment

[The formal result](results/graph-alignment/CHECKS.md) bounds the cost of simultaneous edge coincidences in anchored forests. The [probability proof](results/graph-alignment/README.md) and [work bound](results/graph-alignment/ALGORITHM.md) are written. From the project directory, run `python -B check.py` for tests of the [implementation](results/graph-alignment/match.py), including the deletion invariant and work limits.

[The critical-window checks](results/graph-alignment/TRIMMING.md) include a second Lean theorem for discarding duplicate edge images and numerical examples via `python -B constants.py`. The claims about optimal overlap, online performance and stability have written proofs.

[The forest checks](results/graph-alignment/MERGES.md) give the exact formal scope of the merge bound. Run `python -B check-forest.py` for the direct algorithm. The local matching and quantitative error arguments are written.

[Sparse online thresholds](results/graph-alignment/STAIRCASE.md) are proved on paper. The numerical example uses the eighth and ninth partial sums of an alternating series. The exponential rates condition on a typical second input.

[The labeling checks](results/graph-alignment/LABEL-CHECKS.md) credit two earlier proofs and describe our Lean proof of the finite edit-distance theorem and a separate sign-bias inequality, exported by the same script. Run `python -B check-labels.py` for the five-graph example and nested trees. The asymptotic labeling, list and worst-case results are written proofs.

[The regular graph checks](results/graph-alignment/REGULAR-CHECKS.md) specify code, assumptions and probability guarantees. Run `python -B check-regular.py` for path, cycle and full trial tests. These results are written proofs.

## Monotone binary trees

[The formal lemma](results/monotone-tree/VERIFICATION.md) bounds the probability of an open path when labels can recur between branches. The [dimension theorem](results/monotone-tree/README.md) is written. For both variants through depth 20, follow the [C++17 check](results/monotone-tree/FINITE.md) with assertions enabled.

## Progression colorings

The [Lean proofs](results/progression-coloring/VERIFICATION.md) check what two selected lists detect under explicit hypotheses and the rank bound for the digit moments. Existence of the lists, the [first bound](results/progression-coloring/README.md), the [sharpening by unequal radii](results/progression-coloring/ADAPTIVE.md) and the [density consequence](results/progression-coloring/UNIFORM.md) have written proofs. The [progression-free partition](results/progression-coloring/PARTITIONS.md) is a further written result. Run `python3 -B check.py` and `python3 -B check_partition.py` in `results/progression-coloring`.

## Sums from an additive basis

The [formal implication](results/additive-basis/VERIFICATION.md) recovers the two inputs of a mixed pair of parabolas under a coloring hypothesis. The progression coloring is a cited input. The [infinite construction](results/additive-basis/README.md) and [grouped bound](results/additive-basis/GROUPS.md) are written arguments. To reproduce the finite examples, use `python3 -B check.py` in `results/additive-basis`.

## Original projects

### Transducer degrees

This result has a [standalone Lean project](results/transducer-atoms/proof). Follow the [build and kernel replay instructions](results/transducer-atoms/README.md#verification) in the research note.

### Node reliability

For a quick check, run `python3 -B results/node-reliability/check.py` from the repository root with Python 3.7 or later. This reproduces the polynomial coefficients and both tables. Run `lean results/node-reliability/Certificate.lean` with Lean 4.36.0 for the four witness inequalities and the base of the uniform estimate. The [expected output](results/node-reliability/README.md#reproducing-the-tables) explains the scope of each check.

#### Full theorem

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The toolchain and Mathlib revision are pinned.

The following shell commands fetch only the relevant Mathlib cache entries and build the graph theory result.

```sh
lake exe cache get \
  Mathlib.Combinatorics.SimpleGraph.Acyclic \
  Mathlib.Algebra.BigOperators.Group.Finset.Powerset \
  Mathlib.Basic.Real.Basic \
  Mathlib.Analysis.Calculus.Deriv.Pow \
  Mathlib.Analysis.Calculus.Deriv.Mul \
  Mathlib.Analysis.Calculus.MeanValue \
  Mathlib.Analysis.Calculus.Deriv.MeanValue \
  Mathlib.Analysis.Calculus.LocalExtr.Rolle \
  Mathlib.Analysis.Complex.ExponentialBounds \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring \
  Mathlib.Tactic.IntervalCases
lake build NodeReliability
```

For a separate kernel replay, export the four statements with their transitive dependencies and check the export in an empty Lean environment.

```sh
lake env leanexport NodeReliability -- \
  NodeReliability.tree_one NodeReliability.tree_three \
  NodeReliability.counterexample NodeReliability.brown_mol_false \
  > .lake/node-reliability.export
lake env leanchecker --from-export .lake/node-reliability.export
```

The expected message is `Lean default kernel accepts the solution`. The [entry module](NodeReliability.lean) prints the axioms of the main results. They use only `propext`, `Classical.choice` and `Quot.sound`.
