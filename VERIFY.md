# Checking the results

The [Eulerian orientation checks](results/eulerian-orientations/README.md#verification) cover finite marking, color, port, path and routing identities. Lean checks an induction, a disk contraction and a differential comparison. The graph estimates including the conditional limit theorems and the proposed proof of Conjecture A are written.

The [ternary density certificate](results/ternary-triangles/README.md#verification) checks two inequalities on finite sections using integers. The proof also supplies two Lean lemmas, on paths in coordinate graphs and on the polynomial for independent labels. The enumeration and the remaining asymptotic argument are outside Lean.

The [Lucas sequence tests](results/residue-orbits/README.md#verification) check rank, twist and congruence calculations, as well as small residue sets. The Lean export combines a shifted-square exclusion and the residue descent. Its two classical hypotheses, the index theorem and the counting results are justified in writing.

For [distinct Lucas values](results/lucas-values/README.md#verification), Lean proves a quantitative fifth-index bound inside a real-root box, including the divisor estimate. Python checks the row identities, reflections, modular frequencies and the Pell reduction on finite examples. The general lower bounds, the asymptotic counts and the height cutoff are written arguments.

For [exceptional terms in binary recurrences](results/binary-growth/README.md#verification), Python checks the phase identity, norm and finite substitution matrices. The Lean proof verifies the integer descent under an explicit abc hypothesis. The unconditional growth, counting and winding estimates have written proofs.

For [sliding occupation counts](results/sliding-windows/README.md#verification), the Lean module verifies the finite potential and scalar interval estimates. Exact tests cover excursion deletion, reversal and rare count layers. Numerical tests check the spectra of endpoint-weighted matrices. The universal comparison, fixed-kernel spectrum and rare-block limit are written proofs.

For [limits of covariance tests](results/higher-fkg/README.md#verification), the formal proofs cover the integral covariance identity, a scalar curvature estimate and an ordered-ring expansion. The probability, neighborhood and sparse-graph arguments are written. The profile obstruction uses exhaustive integer tests.

For [exactly one rare label](results/rare-events/README.md#verification), the Lean proof covers directed thinning with exponent between one and two. Composition to arbitrary exponents and the Poisson exposure argument are written. Rational checks test small products.

For [rare counts with limited input reuse](results/rare-counts/README.md#verification), the Lean module proves a finite estimate for summing projected martingale energies. The probability and limit arguments are written. The two exact scripts exercise the projections, the orthogonal graph expansion and its matching terms.

For [group counts](results/occupancy/README.md#verification), the formal result is the one-row contraction for complex weights. Three scripts check the tilt, variance terms and frequency estimates on finite examples. The zero-free induction, variance comparisons, martingale and normal approximation results are written.

[Featured results](README.md) · [Results by subject](results/README.md) · [Conjectures](conjectures/README.md) · [Observations](observations/README.md) · [Version history](VERSIONS.md) · [Novelty and prior work](PRIOR-WORK.md)

The [finite-prime test](results/totient-tangents/README.md) is a written rederivation. The [Hankel note](results/hankel-folding/README.md) distinguishes the regular and variable cases. From its directory, run `python3 -B check.py` with Python 3.9 or later to test 543,744 shifted determinants. Both notes state their prior work.

Open each project's verification link for its exported theorem names and pinned toolchain. Most projects use the following commands from the project directory with [elan](https://github.com/leanprover/elan) installed. Littlewood first needs `python3 fetch.py` to retrieve and hash-check its upstream sources.

```sh
lake exe cache get
sh check-lean.sh
```

The script builds the project, exports the designated proofs and checks them with the default Lean kernel. The expected message is `Lean default kernel accepts the solution`.

Python checkers use the standard library. Run them from the directory containing the relevant note with assertions enabled. The weird-number enumeration uses a C++17 compiler. The unitary perfect number searches require the accompanying prime certificates and factor hints. Numerical examples can check a formula at a cutoff without establishing it for every input.

## Prime-generated streams

[The clock checks](results/stream-extensions/CLOCKS.md) give the exact statements of the two Lean lemmas, one about differences across cuts and one about walks with few residues. The [cycle test](results/stream-extensions/FIBERS.md), [nilpotent-group case](results/stream-extensions/NILPOTENT.md) and [three-state result](results/stream-extensions/SWITCHES.md) are written arguments.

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

<a name="node-reliability"></a>

## Subtree polynomials and tree reliability

The [project verification page](results/subtree-polynomials/VERIFICATION.md) gives the commands for [crossings and reconstruction](results/subtree-polynomials/VERIFICATION.md#crossings-and-reconstruction) and for [the exact inflection counts](results/subtree-polynomials/VERIFICATION.md#inflection-points). Both use the same pinned project directory.

## Transducer degrees

Follow the [build and kernel replay instructions](results/transducer-atoms/README.md#verification) for the [standalone Lean project](results/transducer-atoms/proof).
