# Companion results

[Featured results](README.md) · [Results by subject](results/README.md) · [Conjectures](conjectures/README.md) · [Observations](observations/README.md) · [Verification guide](VERIFY.md) · [Versions](VERSIONS.md) · [Novelty and prior work](PRIOR-WORK.md)

This index links directly to extensions and partial findings. The evidence column applies to the linked claim. Each project’s main note gives the assumptions, sources and remaining questions.

Each [novelty assessment](PRIOR-WORK.md) applies only to the claim described in the linked comparison. **Screened** means we reserve judgment on novelty.

## [Necessary conditions for width-63 Walsh recovery](results/walsh-width/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Paired blocks and marked labels](results/walsh-width/README.md#paired-blocks-and-marked-labels) | [Written proof](results/walsh-width/paper.pdf) and [checker](results/walsh-width/check_layout.py). | [Believed novel](PRIOR-WORK.md#paired-blocks-and-marked-labels-in-walsh-layouts) |
| [Solid block label count](results/walsh-width/README.md#solid-block-label-count) | [Written proof](results/walsh-width/paper.pdf). | [Believed novel](PRIOR-WORK.md#solid-block-label-count-for-walsh-layouts) |
| [Pooled crossing ceiling](results/walsh-width/README.md#pooled-crossing-ceiling) | [Written proof](results/walsh-width/paper.pdf) and [examples](results/walsh-width/crossings.py). | [Screened](PRIOR-WORK.md#pooled-crossing-ceiling-for-walsh-layouts) |
| [Projected support lemma](results/walsh-width/README.md#projected-support-lemma) | [Lean](results/walsh-width/lean/README.md) checks the abstract support bound. | [Screened](PRIOR-WORK.md#projected-support-for-triangular-witnesses) |
| [Polynomial specialization lemma](results/walsh-width/README.md#polynomial-specialization-lemma) | [Lean](results/walsh-width/derivative/README.md) checks the derivative span inclusion. | [Screened](PRIOR-WORK.md#polynomial-column-specialization) |

## [One scale for a continuum of power moments](results/joint-log-quadrature/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Two small-spread regimes](results/joint-log-quadrature/README.md#two-small-spread-regimes) | [Lean](results/joint-log-quadrature/asymptotic/README.md) verifies the two-regime minimax bounds. [Paper](results/joint-log-quadrature/paper.pdf). | [Believed novel](PRIOR-WORK.md#two-regimes-for-small-spread-minimax-error) |
| [Two reciprocal moments](results/joint-log-quadrature/README.md#two-reciprocal-moments) | [Lean](results/joint-log-quadrature/lean/README.md) verifies the signed and minimax bounds. | [Screened](PRIOR-WORK.md#two-reciprocal-moments-with-one-denominator) |
| [Stratified smooth integral scores](results/joint-log-quadrature/README.md#stratified-smooth-integral-scores) | [Lean](results/joint-log-quadrature/deviation/README.md) verifies the five strict comparisons. [Paper](results/joint-log-quadrature/paper.pdf) and [certificate](results/joint-log-quadrature/certificate.py). | [Believed novel](PRIOR-WORK.md#stratified-smooth-integral-score-comparisons) |

## [Natural density and first exclusions for delayed congruences](results/erdos-25/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Capped harmonic first exclusions](results/erdos-25/README.md#capped-harmonic-first-exclusions) | [Written proof](results/erdos-25/paper.pdf). | [Believed novel](PRIOR-WORK.md#capped-harmonic-first-exclusions) |
| [Finite weighted cut inequality](results/erdos-25/README.md#finite-weighted-cut-inequality) | [Lean](results/erdos-25/lean/README.md) checks the conditional finite estimate. | [Screened](PRIOR-WORK.md#finite-weighted-cut-for-delayed-residue-classes) |

## [Sharp heights for a family of width-two integer catalysts](results/catalyst-height/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Integral orbit](results/catalyst-height/README.md#integral-orbit) | [Written proof](results/catalyst-height/paper.pdf). | [Believed novel](PRIOR-WORK.md#integral-orbit-of-width-two-catalysts) |
| [Conditional real frame lower bound](results/catalyst-height/README.md#conditional-real-frame-lower-bound) | [Lean](results/catalyst-height/lean/README.md) checks the real frame inequality. | [Believed novel](PRIOR-WORK.md#conditional-real-frame-lower-bound) |
| [Conditional candidate filters](results/catalyst-height/README.md#conditional-candidate-filters) | [Lean](results/catalyst-height/filters/README.md) checks seven inequalities. | [Believed novel](PRIOR-WORK.md#conditional-catalyst-height-candidate-filters) |
| [Oscillating second term and exact algorithm](results/catalyst-height/README.md#oscillating-second-term-and-exact-algorithm) | [Written proof](results/catalyst-height/paper.pdf) and [exact checks](results/catalyst-height/test_height.py). | [Believed novel](PRIOR-WORK.md#second-term-and-exact-catalyst-height-algorithm) |

## [Maximum commuting families of self-maps](results/commuting-transformations/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Partial maps and commuting cliques](results/commuting-transformations/README.md#partial-maps-and-commuting-cliques) | [Written corollaries](results/commuting-transformations/paper.pdf). | [Known in part](PRIOR-WORK.md#partial-maps-and-cliques-from-the-full-map-classification) |

## [Greedy scores for English peg solitaire](results/peg-solitaire-scores/README.md)

| Companion | Evidence | Novelty |
|---|---|---|
| [Symmetric degree-two bound](results/peg-solitaire-scores/README.md#symmetric-degree-two-bound) | [Partial Lean](results/peg-solitaire-scores/symmetry/README.md) checks the greedy tie cases and priority obstruction. The orbit identification and affine reduction are [written](results/peg-solitaire-scores/paper.pdf). | [Believed novel](PRIOR-WORK.md#symmetric-degree-two-bound-for-peg-solitaire) |

## [Placing competing wire networks in arithmetic tensor geometry](results/wire-placement/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Strict two-hub criterion](results/wire-placement/README.md#strict-two-hub-criterion) | [Lean](results/wire-placement/two-hubs/README.md) checks the arbitrary-site equivalence. | [Believed novel](PRIOR-WORK.md#strict-two-hub-savings-for-arbitrary-terminal-sites) |
| [Sharp planar three-wire gaps](results/wire-placement/README.md#sharp-planar-three-wire-gaps) | [Written](results/wire-placement/paper.pdf) · [Exact examples](results/wire-placement/check_examples.py) | [Believed novel](PRIOR-WORK.md#sharp-planar-gaps-for-three-wires) |
| [Conditional finite error floor](results/wire-placement/README.md#conditional-finite-error-floor) | [Lean](results/wire-placement/entropy-floor/README.md) checks the conditional entropy implication. The arithmetic application is written. | [Known in part](PRIOR-WORK.md#conditional-finite-entropy-floor-for-wire-placement) |

## [Minimum spanning tree costs under connectivity conditioning](results/rwg-mst/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Joint law of threshold component counts](results/rwg-mst/README.md#joint-threshold-law) | [Written theorem and exact checks](results/rwg-mst/README.md#verification) | [Screened](PRIOR-WORK.md#joint-law-of-threshold-component-counts) |

## [Entropy loss under projected translation](results/sldg-entropy/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Quantitative degree-one example](results/sldg-entropy/README.md#a-quantitative-degree-one-example) | [Lean](results/sldg-entropy/lean/AstraLive/Affine.lean) and [rational checks](results/sldg-entropy/check.py). | [Believed novel](PRIOR-WORK.md#quantitative-affine-entropy-loss) |
| [Nodal Strang step](results/sldg-entropy/README.md#a-nodal-strang-step) | [Lean](results/sldg-entropy/lean/AstraLive/Strang.lean) for the specified positive periodic bilinear Gauss scheme. | [Believed novel](PRIOR-WORK.md#entropy-loss-in-a-nodal-strang-cycle) |

## [Semibounded variation on evolution spaces](results/evolution-variation/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Two strict separations](results/evolution-variation/README.md#two-strict-separations) | [Written proof](results/evolution-variation/paper.pdf#page=3) · Examples for each $1<p<\infty$ rule out both converses of the pointwise tests. | [Believed novel](PRIOR-WORK.md#separating-the-two-pointwise-tests) |
| [Nonlocal diffusion](results/evolution-variation/README.md#nonlocal-diffusion) | [Written proof](results/evolution-variation/paper.pdf#page=4) · Only constant coefficients work on Bochner balls. [Lean scalar step](results/evolution-variation/AstraLive/Solution.lean). | [Believed novel](PRIOR-WORK.md#diffusion-on-bochner-balls) |

## [Random signed sums](results/signed-local-limit/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [How much weight can we add?](results/signed-local-limit/README.md#how-much-weight-can-we-add) | [Written proof](results/signed-local-limit/paper.pdf#page=3) · A single crossing, its second-order location and the gain for regularly varying Roth–Szekeres weights. | [Believed novel](PRIOR-WORK.md#the-cutoff-for-an-additional-weight) |
| [Infinitely many reversals](results/signed-local-limit/README.md#infinitely-many-reversals) | [Written proof](results/signed-local-limit/paper.pdf#page=5) · A strictly increasing sequence between $k$ and $6k$ with both signs of the change infinitely often. | [Believed novel](PRIOR-WORK.md#sparse-jumps-in-the-weights) |

## [Local monotone decomposition](results/local-monotone-decomposition/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [A weighted energy test on a closed ball](results/local-monotone-decomposition/README.md#the-weighted-energy-test) | [Written proof](results/local-monotone-decomposition/paper.pdf#page=2) · Exact criterion and least axial increments for scalar nonlocal diffusion. [Lean](results/local-monotone-decomposition/AstraLive/Solution.lean) covers one scalar inequality. | [Believed novel](PRIOR-WORK.md#energy-of-the-diffusion-coefficient) |
| [Which defects force a splitting?](results/local-monotone-decomposition/README.md#which-defects-force-a-splitting) | [Written proof](results/local-monotone-decomposition/paper.pdf#page=3) · Sharp small-scale condition for a universal guarantee with a Hilbertian compact seminorm. | [Believed novel](PRIOR-WORK.md#the-quadratic-defect-threshold) |

## [Cycle multiplicities in permutations](results/distinct-cycles/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Oscillations under every higher cap](results/distinct-cycles/README.md#when-repeated-lengths-are-allowed) | [Written proof](results/distinct-cycles/paper.pdf#page=3) · Scaled limits for first differences and opposite eventual signs in two classes for each fixed cap of at least two. | [Believed novel](PRIOR-WORK.md#oscillations-under-higher-cycle-caps) |

## [Laplacian entropy of trees](results/laplacian-entropy/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Sharp path deficit per extra leaf](results/laplacian-entropy/README.md#the-cost-of-an-extra-leaf) | [Written proof](results/laplacian-entropy/paper.pdf#page=5) · [Exact tree tests](results/laplacian-entropy/check.py) · [Lean gain inequality](results/laplacian-entropy/AstraLive/Solution.lean) | [Believed novel](PRIOR-WORK.md#laplacian-entropy-of-connected-graphs-and-trees) |

## [Vertex sampling and graphex convergence](results/graphex-sampling/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Quantitative sampling stability](results/graphex-sampling/README.md#how-much-error-can-sampling-hide) | [Written proof](results/graphex-sampling/paper.pdf) · Sharp moment bounds and the critical logarithmic powers for finite-order tests. | [Believed novel](PRIOR-WORK.md#vertex-sampling-and-graphex-convergence) |
| [Jump convergence and time calibration](results/graphex-sampling/README.md#recovering-the-missing-time-scale) | [Written proof](results/graphex-sampling/paper.pdf) · Recover the time scale from late graphs and characterize convergence up to deterministic rescaling. | [Believed novel](PRIOR-WORK.md#vertex-sampling-and-graphex-convergence) |

## [Weak closure of sparse quadratic forms](results/bernoulli-closure/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Prescribed sampling probabilities](results/bernoulli-closure/README.md#prescribed-sampling-probabilities) | [Written proof](results/bernoulli-closure/paper.pdf) · Classify trimmed graph limits and all compatible limiting means for fixed arrays of vanishing probabilities. | [Believed novel](PRIOR-WORK.md#weak-closure-of-sparse-quadratic-forms) |

## [Sharp tail constants for Poisson sums](results/poisson-tails/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Tails for conditionally centered marks](results/poisson-tails/README.md#when-the-mean-of-each-mark-vanishes) | [Written proof](results/poisson-tails/paper.pdf) · Independent marks with zero conditional mean and nonzero variance change the scale of both tails. | [Believed novel](PRIOR-WORK.md#sharp-tail-constants-for-poisson-sums) |

## [Poisson limits of sparse polynomials](results/rare-patterns/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Local constraints and the zero event](results/rare-patterns/README.md#local-constraints-and-the-zero-event) | [Written proof](results/rare-patterns/paper.pdf) · Under bounded mean and unit marks, one avoidance probability determines the full labeled law for the specified rare events. | [Believed novel](PRIOR-WORK.md#poisson-limits-of-sparse-polynomials) |

## [Degree thirteen on the square](results/square13/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Positive weights and closed-square support](results/square13/positive.md) | [Paper](results/square13/positive.pdf) · [Exact exclusions](results/square13/lower37.py) · [Attainment](results/square13/upper37.py) · [Three Lean lemmas](results/square13/AstraLive/Positive.lean) | [Believed novel](PRIOR-WORK.md#degree-thirteen-on-the-square) |

## [Catch-Up](results/catch-up/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Complete sequences with a forced win](results/catch-up/README.md#complete-sequences) | [Written proof](results/catch-up/large-openings.pdf) · [Partial Lean](results/catch-up/model/AstraLive/Solution.lean) · [Checks](results/catch-up/verify.py) | [Believed novel](PRIOR-WORK.md#complete-sequences-in-catch-up) |
| [Three and five adjacent pairs](results/catch-up/README.md#adjacent-pairs) | [Written proof](results/catch-up/large-openings.pdf) · [Checks](results/catch-up/three_pairs.py) | [Believed novel](PRIOR-WORK.md#adjacent-pairs-in-catch-up) |

## [Random completion](results/clique-phases/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Optimal balanced hosts for graph targets](results/clique-phases/README.md#other-target-graphs) | [Written proof](results/clique-phases/paper.pdf) · [Forest checks](results/monochromatic-poisson/graph_check.py) | [Believed novel](PRIOR-WORK.md#completion-for-graph-targets) |

## [Monochromatic hyperedges](results/monochromatic-poisson/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Two passes when means escape](results/monochromatic-poisson/README.md#two-passes-when-means-escape) | [Written proof](results/monochromatic-poisson/paper.pdf) · [Algorithm and checks](results/monochromatic-poisson/greedy.py) | [Believed novel](PRIOR-WORK.md#poisson-limits-for-monochromatic-hyperedges) |
| [Sharp error for graphs](results/monochromatic-poisson/README.md#sharp-error-for-graphs) | [Written proof](results/monochromatic-poisson/paper.pdf) · [Forest checks](results/monochromatic-poisson/graph_check.py) | [Believed novel](PRIOR-WORK.md#sharp-poisson-error-for-graphs) |

## [Quartic Freud recurrence](results/nevai/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Logarithmic multiplicity at fixed positive boundary](results/nevai/MULTIPLICITY.md) | Written · [Interval checks](results/nevai/check.py) | [Believed novel](PRIOR-WORK.md#the-quartic-freud-recurrence) |
| [Finite-array proof at zero boundary](results/nevai/ELEMENTARY.md) | Written · [Two Lean lemmas](results/nevai/AstraLive/Arrays.lean) | [Known in part](PRIOR-WORK.md#zero-boundary-uniqueness) |

## [Soifer's six class](results/soifer/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Three-variable decision for rational polygons](results/soifer/POLYGONS.md) | Written · [Solver](results/soifer/allchords.py) · [Cross-check](results/soifer/crosscheck.py) | [Screened](PRIOR-WORK.md#soifers-six-class) |

## [Co-training from low-rank pairs](results/cotrain/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Optimal passive label dependence](results/cotrain/LABELS.md) | Written proof by localized packing and two lower bounds | [Believed novel](PRIOR-WORK.md#co-training-from-low-rank-pairs) |

## [Two stochastic Weiss conditions](results/weiss/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Spectral bands in the stochastic Weiss test](results/weiss/BANDS.md) | Written proof and [scalar Lean estimates](results/weiss/AstraLive/Bands.lean) | [Believed novel](PRIOR-WORK.md#spectral-bands-in-the-stochastic-weiss-test) |

## [Eulerian orientations](results/eulerian-orientations/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [A stronger coefficient than Conjecture A](results/eulerian-orientations/CONJECTURE-A.md) | [Lean proof of (1)](results/eulerian-orientations/uniform/README.md) · [Paper](results/eulerian-orientations/paper.pdf) · [Lean proof of (2)](results/eulerian-orientations/packing/README.md) | [Believed novel](PRIOR-WORK.md#eulerian-orientations) |
| [Correlations at free ports](results/eulerian-orientations/PORTS.md) | Written argument and [exact tests](results/eulerian-orientations/check_ports.py) | [Screened](PRIOR-WORK.md#free-eulerian-ports) |
| [Smaller upper examples by greedy pairing](results/eulerian-orientations/GREEDY.md) | Written argument and [partial matching tests](results/eulerian-orientations/check_greedy.py) | [Believed novel](PRIOR-WORK.md#greedy-orientation-bound) |
| [Orientation concentration and marked lengths](results/eulerian-orientations/SATURATION.md) | Written argument using the numerical bound and the first moments | [Believed novel](PRIOR-WORK.md#orientation-concentration) |
| [Conditional limits for ranked circuit sizes](results/eulerian-orientations/ROUTING.md) | Written argument and [projection tests](results/eulerian-orientations/check_routing.py) | [Believed novel](PRIOR-WORK.md#conditional-circuit-sizes) |

## [Ternary distance-three triangles](results/ternary-triangles/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Two construction tests](results/ternary-triangles/OBSTRUCTIONS.md) | Finite obstruction and [exact checker](results/ternary-triangles/check_obstructions.py) | [Screened](PRIOR-WORK.md#ternary-construction-tests) |

## [Random graph alignment](results/graph-alignment/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Edit distance at constant average degree and matching forests via local statistics](results/graph-alignment/FORESTS.md) | Written proof and Lean bound for skipped merges | [Screened](PRIOR-WORK.md#common-forests) |
| [A quadratic algorithm and an expected error bound for independent copies](results/graph-alignment/RANK.md) | Written proof with tested implementation | [Screened](PRIOR-WORK.md#common-forests) |
| [Sharp surplus and a polynomial algorithm on regular graphs](results/graph-alignment/REGULAR.md) | Written proof, [implementation](results/graph-alignment/regular.py) and [checks](results/graph-alignment/REGULAR-CHECKS.md) | [Screened](PRIOR-WORK.md#regular-graphs) |
| [Alignment thresholds across growing regular degrees](results/graph-alignment/REGULAR-RANGE.md) | Written proof | [Screened](PRIOR-WORK.md#regular-graphs) |
| [A fixed template capturing half the surplus](results/graph-alignment/REGULAR-TEMPLATE.md) | Written proof | [Screened](PRIOR-WORK.md#regular-graphs) |
| [Optimum and number of good alignments in the critical and dense regimes](results/graph-alignment/THRESHOLD.md) | Written proof and Lean trimming inequality | [Believed novel](PRIOR-WORK.md#critical-graph-alignment) |
| [Sharp online limit in the critical window and the dense regime](results/graph-alignment/ONLINE.md) | Written proof with numerical examples | [Screened](PRIOR-WORK.md#online-alignment-and-stability) |
| [Online performance at sparse power laws and two conditional upper-tail rates](results/graph-alignment/STAIRCASE.md) | Written proof | [Screened](PRIOR-WORK.md#online-alignment-and-stability) |
| [Canonical graph labeling and expected edit distance](results/graph-alignment/CANONICAL.md) | [Alternative Lean proof of the known finite theorem](results/graph-alignment/LABEL-CHECKS.md) and written asymptotics | [Known in part](PRIOR-WORK.md#canonical-graph-distance) |
| [Near-maximal loss on nearly identical inputs](results/graph-alignment/WORST.md) | Written proof using a cyclic group action | [Screened](PRIOR-WORK.md#labeling-rules) |
| [Sharp gain from choosing a rule or comparing lists](results/graph-alignment/DENSE.md) | Written proof for one comparison and small tilts | [Screened](PRIOR-WORK.md#labeling-rules) |
| [Labeling lists at the square-root boundary](results/graph-alignment/LABEL-BOUNDARY.md) | Written proof for all list sizes | [Screened](PRIOR-WORK.md#labeling-rules) |
| [Sparse paired lists and nested tree patterns](results/graph-alignment/LABEL-SPARSE.md) | Written proof and [finite checks](results/graph-alignment/check-labels.py) | [Screened](PRIOR-WORK.md#labeling-rules) |
| [Agreement gap, sensitivity and a stability obstruction](results/graph-alignment/STABILITY.md) | Written proof | [Screened](PRIOR-WORK.md#online-alignment-and-stability) |

## [Independent sets in caterpillars and trees](results/independent-set-counts/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [A lower growth exponent of 13/20, already with at most four leaves per spine vertex](results/independent-set-counts/LOWER.md) | Lean | [Screened](PRIOR-WORK.md#independent-sets) |

## [Subtree polynomials and tree reliability](results/subtree-polynomials/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Polynomial differences and prescribed reliability intersections](results/subtree-polynomials/crossings.md) | Lean and written corollaries | [Screened](PRIOR-WORK.md#subtree-polynomials) |
| [The 30-vertex pair, its extensions and exponential decay of reconstruction ratios](results/subtree-polynomials/reconstruction.md) | Lean for the pair, written extensions | [Screened](PRIOR-WORK.md#subtree-polynomials) |
| [Three inflection points in a singly subdivided star](results/subtree-polynomials/INFLECTIONS.md) | [Lean and exact checks](results/subtree-polynomials/VERIFICATION.md#inflection-points) | [Screened](PRIOR-WORK.md#node-reliability) |

## [Asymmetry in separating words](results/word-separation/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [A stronger lower bound on the exponent using permutation groups](results/word-separation/PERMUTATIONS.md) | Written | [Known in part](PRIOR-WORK.md#separating-words) |
| [The separation ratio for deterministic and nondeterministic automata at fixed length](results/word-separation/LENGTH.md) | Written | [Screened](PRIOR-WORK.md#word-length-and-reversal) |
| [A shorter witness to the deterministic reversal gap](results/word-separation/REVERSAL.md) | Written | [Screened](PRIOR-WORK.md#word-length-and-reversal) |
| [A single-exponential length threshold for that gap](results/word-separation/GROUPS.md) | Written | [Screened](PRIOR-WORK.md#word-length-and-reversal) |

## [Degrees of infinite streams](results/stream-extensions/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Continuum many minimal covers under rapid gap growth and periodicity hypotheses](results/stream-extensions/COVERS.md) | Written | [Screened](PRIOR-WORK.md#other-stream-degrees) |
| [A necessary inclusion between prime sets and equality under bounded discrepancy](results/stream-extensions/PRIMES.md) | Written | [Screened](PRIOR-WORK.md#other-stream-degrees) |
| [Output lengths and the cycle test for recurrent states](results/stream-extensions/FIBERS.md) | Written proof and [Lean clock lemma](results/stream-extensions/CLOCKS.md) | [Believed novel](PRIOR-WORK.md#prime-stream-clocks) |
| [Prime-set equality for nilpotent transition groups](results/stream-extensions/NILPOTENT.md) | Written proof using the clock lemma | [Believed novel](PRIOR-WORK.md#prime-stream-clocks) |
| [Three-state machines and the discrepancy gap](results/stream-extensions/SWITCHES.md) | Written proof and [Lean walk bound](results/stream-extensions/CLOCKS.md) | [Believed novel](PRIOR-WORK.md#prime-stream-clocks) |

## [Progression colorings](results/progression-coloring/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [A smaller palette from unequal block radii](results/progression-coloring/ADAPTIVE.md) | Written | [Screened](PRIOR-WORK.md#progression-colorings) |
| [Detecting changes with different tests on the two words](results/progression-coloring/SELECTION.md) | Written, Lean for the deterministic implication | [Screened](PRIOR-WORK.md#other-coloring-results) |
| [A stronger bound on pattern counts in uniform cyclic sets](results/progression-coloring/UNIFORM.md) | Written | [Screened](PRIOR-WORK.md#other-coloring-results) |
| [Progression-free partitions with small Fourier coefficients and random-scale cube counts](results/progression-coloring/PARTITIONS.md) | Written, Lean for the rank bound | [Screened](PRIOR-WORK.md#other-coloring-results) |

## [Sums from an additive basis](results/additive-basis/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Grouping the labels to save a full second factor of log log n](results/additive-basis/GROUPS.md) | Written | [Believed novel](PRIOR-WORK.md#additive-bases) |

## [A range obstruction for representation functions](results/representation-range/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [A criterion for the enlarged range with a fixed number of summands](results/representation-range/CRITERION.md) | Written | [Screened](PRIOR-WORK.md#representation-ranges) |

## [Prescribed representation profiles](results/representation-profiles/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [A quantitative error bound and an inverse theorem using convolution roots](results/representation-profiles/PROFILES.md) | Written | [Screened](PRIOR-WORK.md#prescribed-profiles) |
| [Why the convolution identity must include zero](results/representation-profiles/ORIGIN.md) | Written counterexample to the weaker test | [Screened](PRIOR-WORK.md#prescribed-profiles) |

## [Lucas terms in prescribed square classes](results/residue-orbits/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Recurring classes through index seven](results/residue-orbits/SEVENTH.md) | Written proof with the height law of the associated elliptic twist | [Believed novel](PRIOR-WORK.md#seventh-term-counts) |
| [Counting different seventh-term classes](results/residue-orbits/SIEVE.md) | Written proof and [finite checks](results/residue-orbits/check_seventh.py) | [Believed novel](PRIOR-WORK.md#seventh-term-counts) |
| [Two shifted families of simultaneous residue sets](results/residue-orbits/SHIFTS.md) | Written proof and [Lean reduction under two inputs](results/residue-orbits/ResidueChecks.lean) | [Believed novel](PRIOR-WORK.md#shifted-lucas-terms) |
| [Sublogarithmic multiplicity and sparse collisions](results/residue-orbits/COUNTING.md) | Written proof using linear forms in logarithms and fixed-degree finiteness | [Believed novel](PRIOR-WORK.md#residue-multiplicities) |
| [Square and prime times square cases](results/residue-orbits/FILTER.md) | Written deductions and [local divisor checks](results/residue-orbits/check_filter.py) | [Screened](PRIOR-WORK.md#prime-multiple-filter) |

## [Counting distinct Lucas values](results/lucas-values/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Counting square inputs up to exponential height](results/lucas-values/TAIL.md) | Written proof and [Pell and Fourier checks](results/lucas-values/check_tail.py). The unrestricted extension uses an external abc bound. | [Believed novel](PRIOR-WORK.md#square-coordinate-tail) |

## [Exceptional small terms in binary recurrences](results/binary-growth/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Uniform growth near rational directions](results/binary-growth/WINDING.md) | Written bound on the common divisor of the index minus one and the winding number. | [Believed novel](PRIOR-WORK.md#rational-directions-in-a-binary-recurrence) |
| [An abc criterion for growth](results/binary-growth/ABC.md) | [External abc input](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L60) and local conditional [Lean norm estimate](results/binary-growth/NormBound.lean). | [Screened](PRIOR-WORK.md#an-abc-criterion-for-growth) |

## [Sliding occupation counts](results/sliding-windows/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Low spectrum for a fixed chain](results/sliding-windows/SPECTRUM.md) | Written proof with a [cycle closure estimate](results/sliding-windows/CLOSING.md). | [Believed novel](PRIOR-WORK.md#fixed-window-spectrum) |
| [Eigenvalue expansions](results/sliding-windows/EXPANSIONS.md) | Written proof and [numerical checks](results/sliding-windows/check_spectrum.py). | [Believed novel](PRIOR-WORK.md#window-eigenvalue-expansions) |
| [Exact optimum in the rare-block limit](results/sliding-windows/RARE.md) | Written proof for ordered limits and [finite layers](results/sliding-windows/check_rare.py). | [Believed novel](PRIOR-WORK.md#rare-block-optimum) |
| [Sharp stopped inequality](results/sliding-windows/STOPPED.md) | Written proof with [Lean potential theorem](results/sliding-windows/Window.lean). | [Believed novel](PRIOR-WORK.md#stopped-chain-inequality) |

## [Limits of covariance tests](results/higher-fkg/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Quantitative independence in the UI closure](results/higher-fkg/KAHN.md) | Written proof with [Lean curvature estimate](results/higher-fkg/Higher.lean). | [Believed novel](PRIOR-WORK.md#independence-in-the-ui-closure) |
| [Higher correlations on sparse graphs](results/higher-fkg/GRAPH.md) | Written induction with [formal switch algebra](results/higher-fkg/Higher.lean) and [exact checks](results/higher-fkg/check_graph.py). | [Believed novel](PRIOR-WORK.md#higher-correlations-on-sparse-graphs) |
| [Failure of a three-replica induction](results/higher-fkg/PROFILES.md) | [Integer enumeration](results/higher-fkg/check_profiles.py) for an exchangeable test law. | [Screened](PRIOR-WORK.md#three-replica-obstruction) |

## [Exactly one rare label](results/rare-events/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Directed thinning](results/rare-events/THINNING.md) | [Lean induction](results/rare-events/Thinning.lean) and written extension by composition. | [Believed novel](PRIOR-WORK.md#directed-thinning) |

## [Rare counts with limited input reuse](results/rare-counts/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Poisson approximation of the read-two vector](results/rare-counts/READ-TWO.md) | Written proof and [exact Walsh checks](results/rare-counts/check_read_two.py). | [Believed novel](PRIOR-WORK.md#poisson-approximation-of-the-vector) |
| [Strong FKG equality and approximate separation](results/rare-counts/EQUALITY.md) | Written proof for finite products. | [Believed novel](PRIOR-WORK.md#branches-at-equality) |
| [Growing reuse by recursive splitting](results/rare-counts/SPLIT.md) | Written proof using relative entropy and a stronger projection estimate. | [Believed novel](PRIOR-WORK.md#recursive-splitting-of-rare-indicators) |

## [Normal approximation for group counts](results/occupancy/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Vacancy polynomials](results/occupancy/ZERO.md) | [Lean finite polydisc and tilted ratio](results/occupancy/finite-disk/README.md) · [Row contraction](results/occupancy/Tilt.lean). The countable and Poisson extensions are written. | [Believed novel](PRIOR-WORK.md#vacancy-polynomials) |
| [Frequency counts](results/occupancy/FREQUENCIES.md) | Written proof and [variance checks](results/occupancy/check_frequencies.py). | [Believed novel](PRIOR-WORK.md#frequencies-in-groups) |
| [Joint frequency counts](results/occupancy/JOINT.md) | Written proof and [projection checks](results/occupancy/check_joint.py). | [Believed novel](PRIOR-WORK.md#joint-occupancy-approximation) |
| [Read-$k$ scores](results/occupancy/MARTINGALE.md) | Written proof using a predictable covariance estimate. | [Believed novel](PRIOR-WORK.md#predictable-variation-under-limited-reuse) |
| [Local vertex counts](results/occupancy/PARITY.md) | Written Fourier proof and span-one example. | [Believed novel](PRIOR-WORK.md#parity-in-local-vertex-counts) |
| [Components at sampling scale](results/occupancy/ACTIVE.md) | Written quantitative reduction and infinite path example. | [Believed novel](PRIOR-WORK.md#components-at-sampling-scale) |

## [Sums of adjacent products](results/sun-products/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Sun’s Conjecture 4.8(ii), an explicit range, eventual existence and other choices of last entry](results/sun-products/POWERS.md) | Lean for uniqueness, computation and written proof for existence in the stated ranges | [Screened](PRIOR-WORK.md#adjacent-products) |

## [Unitary perfect numbers](results/unitary-perfect/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Exclusion of a family with two repeated odd prime squares](results/unitary-perfect/R1.md) | Searches and Lean lemmas | [Screened](PRIOR-WORK.md#unitary-perfect-numbers) |
| [The complete classification through 10¹⁰⁰](results/unitary-perfect/SIZE.md) | [Lean proof](results/unitary-perfect/AstraLive/Solution.lean) · [Paper](results/unitary-perfect/size100.pdf) · [Replay](results/unitary-perfect/VERIFICATION.md) | [Believed novel](PRIOR-WORK.md#the-size-bound-for-a-sixth-unitary-perfect-number) |
| [Bounds for repeated prime factors](results/unitary-perfect/SIEVE.md) | Written | [Screened](PRIOR-WORK.md#unitary-perfect-numbers) |
| [A partial certificate at exponent 18 with one unresolved prefix](results/unitary-perfect/README.md#a-partial-split-at-exponent-18) | Finite check | [Screened](PRIOR-WORK.md#unitary-perfect-numbers) |

## [Weird numbers with two odd primes](results/weird-numbers/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Enumeration through k = 23](results/weird-numbers/COUNTING.md) | C++ and tabulated counts | [Screened](PRIOR-WORK.md#weird-numbers) |
| [Sieve bounds for the two-odd-prime family](results/weird-numbers/SIEVE.md) | Written | [Screened](PRIOR-WORK.md#weird-numbers) |

## [Finite Pierce expansions](results/pierce-expansions/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Refinement using curvature, giving the exponent 816/2789 plus epsilon](results/pierce-expansions/CURVATURE.md) | Written | [Screened](PRIOR-WORK.md#pierce-expansions) |
| [Projected directions, giving the exponent 19/65 plus epsilon](results/pierce-expansions/DIRECTIONS.md) | Written | [Screened](PRIOR-WORK.md#pierce-expansions) |

## [Derivative sampling at Gauss nodes](results/gauss-sampling/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [The extremal point for higher derivatives and the cases of equality](results/gauss-sampling/HIGHER.md) | Written | [Screened](PRIOR-WORK.md#derivative-sampling) |

## December 15 studies

| Companion | Evidence | Novelty |
|---|---|---|
| [Minimal real sup-norm orbits](results/ternary-periods/REAL.md) | Written reduction | [Screened](PRIOR-WORK.md#ternary-periods) |
| [A110128 minimum order](results/absolute-gap/MINIMAL.md) | Written · checks | [Known in part](PRIOR-WORK.md#absolute-gap-permutations) |
| [A110128 order, degree and dimension](results/absolute-gap/CURVE.md) | Written · exact certificates | [Known in part](PRIOR-WORK.md#absolute-gap-permutations) |
| [Special numbers in algebraic bases](results/kimberling-23/CATALOGUE.md) | Written | [Known in part](PRIOR-WORK.md#special-numbers) |
| [Binary test and size of the special set](results/kimberling-23/BINARY.md) | Written | [Known in part](PRIOR-WORK.md#special-numbers) |
| [Simultaneous subproduct law](results/kimberling-12/LAW.md) | Written · conditional | [Screened](PRIOR-WORK.md#prime-separator-array) |
| [A prime dilation test](results/kimberling-12/DILATION.md) | Written · conditional application | [Screened](PRIOR-WORK.md#prime-dilation) |
| [Spectral and prediction tests](results/kimberling-12/SPECTRUM.md) | Written · necessary conditions | [Screened](PRIOR-WORK.md#prime-dilation) |
| [Joint concentration at a fixed time](results/random-collatz/DEPTH.md) | Written | [Screened](PRIOR-WORK.md#random-signs) |
| [Stopped contraction in selected classes](results/random-collatz/ZERO.md) | Written · checks | [Screened](PRIOR-WORK.md#random-signs) |
| [Rational comparisons and a counterexample](results/random-collatz/CHARGING.md) | Written · checks | [Screened](PRIOR-WORK.md#fresh-entrances) |
| [Fresh entrances near a sign](results/random-collatz/ENTRANCE.md) | Written · checks | [Screened](PRIOR-WORK.md#fresh-entrances) |
| [Bounded real trajectories and returns near a sign](results/random-collatz/TRAPS.md) | Written proof · exact finite horizon | [Screened](PRIOR-WORK.md#bounded-real-trajectories) |
| [Sparse multiples and grammar separation](results/word-separation/CFG.md) | Written | [Screened](PRIOR-WORK.md#sparse-separation) |
| [Separation under shared substitutions](results/word-separation/GRAMMARS.md) | Written bounds and grammar checks | [Screened](PRIOR-WORK.md#shared-substitutions) |
| [Primitive words with fixed markers](results/word-separation/MARKERS.md) | Written · checks | [Screened](PRIOR-WORK.md#fixed-markers) |
| [Conditional prime bands](results/totient-tangents/SMOOTH.md) | Written · conditional | [Screened](PRIOR-WORK.md#conditional-prime-bands) |

## [Kimberling coverage](results/kimberling-coverage/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Inversions and upward lengths](results/kimberling-coverage/ORDER.md) | Written arguments, constant and inversion checks | [Screened](PRIOR-WORK.md#inversions) |
| [Coverage from the position distribution](results/kimberling-coverage/PROFILE.md) | Written proof · finite comparisons | [Screened](PRIOR-WORK.md#position-profiles) |

## [Squares of cubes](results/cube-diagonals/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Opposite roots in a progression](results/cube-diagonals/CENTER.md) | Written reduction · exact search | [Screened](PRIOR-WORK.md#two-cube-square-exclusions) |
| [Positive integer roots through 48](results/cube-diagonals/DIAGONALS.md) | Exhaustive search | [Screened](PRIOR-WORK.md#two-cube-square-exclusions) |

## [Multipliers in prime chains](results/erdos-695/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Departure after 209 twos](results/erdos-695/README.md#departure-after-209-twos) | [Lean](results/erdos-695/lean/README.md) verifies Proposition 4. | [Believed novel](PRIOR-WORK.md#695-exit-multiplier-restriction) |
| [Iterated-logarithm bound](results/erdos-695/README.md#iterated-logarithm-bound) | [Written proof](results/erdos-695/paper.pdf) and [finite checks](results/erdos-695/check.py). | [Believed novel](PRIOR-WORK.md#695-iterated-logarithm-estimate) |
| [Conditional arbitrary-base bound](results/erdos-695/README.md#conditional-arbitrary-base-bound) | [Written proof](results/erdos-695/paper.pdf). | [Believed novel](PRIOR-WORK.md#695-arbitrary-conditional-base) |
| [Conditional power gain](results/erdos-695/README.md#conditional-power-gain) | [Written proof](results/erdos-695/paper.pdf). | [Believed novel](PRIOR-WORK.md#695-conditional-weighted-gain) |
| [Fixed admissible multipliers](results/erdos-695/README.md#fixed-admissible-multipliers) | [Written proof](results/erdos-695/localseed.pdf). | [Believed novel](PRIOR-WORK.md#695-fixed-multiplier-classification) |
| [Least locally admissible multiplier](results/erdos-695/README.md#least-locally-admissible-multiplier) | [Written proof](results/erdos-695/localseed.pdf) and [examples](results/erdos-695/local.py). | [Believed novel](PRIOR-WORK.md#695-least-admissible-jump) |
| [Many admissible jumps in one word](results/erdos-695/README.md#many-admissible-jumps-in-one-word) | [Written proof](results/erdos-695/localseed.pdf). | [Believed novel](PRIOR-WORK.md#695-multiple-admissible-jumps) |
| [Rough integer chains with recurrent prime blocks](results/erdos-695/README.md#rough-integer-chains-with-recurrent-prime-blocks) | [Written proof](results/erdos-695/localseed.pdf). | [Believed novel](PRIOR-WORK.md#695-rough-chain-example) |

## [A direct evaluation of the AMRR constant term](results/amrr-constant-term/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Literal reversed exponents](results/amrr-constant-term/README.md#literal-reversed-exponents) | [Lean](results/amrr-constant-term/lean/README.md) verifies the literal online display has constant term 1. | [Screened](PRIOR-WORK.md#the-literal-amrr-exponents) |
| [Triangular coefficient identity](results/amrr-constant-term/README.md#triangular-coefficient-identity) | [Lean](results/amrr-constant-term/straightening/README.md) verifies the rational polynomial lemma. [Paper](results/amrr-constant-term/paper.pdf). | [Believed novel](PRIOR-WORK.md#triangular-coefficient-extraction-for-alternating-polynomials) |

## [Two scalar functional equations of Bar-Natan](results/bar-natan-equations/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Analytic classification and the symmetry condition](results/bar-natan-equations/README.md#analytic-classification-and-the-symmetry-condition) | [Lean](results/bar-natan-equations/classification/README.md) verifies the global analytic classification, parity criterion and unique balanced pair for the rescaled equations. [Paper](results/bar-natan-equations/paper.pdf). | [Believed novel](PRIOR-WORK.md#analytic-classification-and-the-bar-natan-symmetry) |
| [Formal series and the two-arrow conditions](results/bar-natan-equations/README.md#formal-series-and-the-two-arrow-conditions) | [Lean](results/bar-natan-equations/formal/README.md) verifies the formal classification and coordinate conditions. The [paper](results/bar-natan-equations/paper.pdf) proves the two-arrow passage and cutoff. | [Believed novel](PRIOR-WORK.md#formal-series-and-the-restricted-two-arrow-condition) |

## [Upper bounds and odd barriers for prime factor counts](results/erdos-413/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [The eight odd barriers](results/erdos-413/README.md#the-eight-odd-barriers) | [Lean](results/erdos-413/lean/README.md) verifies the exact odd classification. | [Believed novel](PRIOR-WORK.md#413-exact-odd-list) |
| [A proper power at the first predecessor](results/erdos-413/README.md#a-proper-power-at-the-first-predecessor) | [Written proof](results/erdos-413/paper.pdf). | [Believed novel](PRIOR-WORK.md#413-first-predecessor-restriction) |
| [A square at the second predecessor](results/erdos-413/README.md#a-square-at-the-second-predecessor) | [Written proof](results/erdos-413/paper.pdf). | [Screened](PRIOR-WORK.md#413-square-predecessor-lemma) |
| [An upper bound for nonordinary barriers](results/erdos-413/README.md#an-upper-bound-for-nonordinary-barriers) | [Written proof](results/erdos-413/paper.pdf). | [Believed novel](PRIOR-WORK.md#413-nonordinary-barrier-bound) |
| [Counting late failures](results/erdos-413/README.md#counting-late-failures) | [Written proof](results/erdos-413/paper.pdf). | [Believed novel](PRIOR-WORK.md#413-late-failure-rate) |
| [A conditional route to infinitude](results/erdos-413/README.md#a-conditional-route-to-infinitude) | [Written implication](results/erdos-413/paper.pdf). | [Believed novel](PRIOR-WORK.md#413-growing-prime-tuple-criterion) |

## [How precision replaces parallel runs in arithmetic wire cost](results/folded-wire/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Retained squared mass and inverse cost](results/folded-wire/README.md#retained-squared-mass-and-inverse-cost) | [Paper](results/folded-wire/paper.pdf) and [conditional Lean step](results/folded-wire/mass-limit/README.md). | [Believed novel](PRIOR-WORK.md#folded-wire-retained-mass-and-inverse-cost) |
| [Joint Gaussian transition](results/folded-wire/README.md#joint-gaussian-transition) | [Written proof](results/folded-wire/paper.pdf) and [finite example](results/folded-wire/wire_examples.py). | [Believed novel](PRIOR-WORK.md#folded-wire-joint-gaussian-transition) |
| [Finite cut transport](results/folded-wire/README.md#finite-cut-transport) | [Lean](results/folded-wire/transport/README.md) verifies the finite implication. | [Screened](PRIOR-WORK.md#folded-wire-finite-cut-transport) |
| [Capped fractional cost](results/folded-wire/README.md#capped-fractional-cost) | [Lean](results/folded-wire/greedy/README.md) verifies the dual optimum and selected threshold. | [Screened](PRIOR-WORK.md#folded-wire-capped-fractional-duality) |
| [Exact threshold attainment](results/folded-wire/README.md#exact-threshold-attainment) | [Lean](results/folded-wire/saturation/README.md) verifies both directions for the finite abstract profiles. | [Screened](PRIOR-WORK.md#folded-wire-exact-threshold-attainment) |
| [Simultaneous integer powers for bounded digits](results/folded-wire/README.md#simultaneous-integer-powers-for-bounded-digits) | [Lean](results/folded-wire/simultaneous/README.md) verifies the finite existence and correction bound. | [Screened](PRIOR-WORK.md#folded-wire-simultaneous-integer-powers) |

## [Clique restrictions in a smallest non-seven-colorable 2-planar graph](results/two-planar-cliques/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Crossing-corner triangles and one prism drawing](results/two-planar-cliques/README.md#crossing-corner-triangles-and-one-prism-drawing) | [Written proof](results/two-planar-cliques/paper.pdf) and [finite cases](results/two-planar-cliques/cut_check.py). | [Screened](PRIOR-WORK.md#crossing-corner-triangles-in-two-planar-graphs) |

## [The two largest exceptions in Erdős Problem 889](results/erdos-889/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Largest start for exact prime-power components](results/erdos-889/README.md#exact-prime-power-components) | Written · [Paper](results/erdos-889/paper.pdf) | [Believed novel](PRIOR-WORK.md#889-maximum-80) |
| [Finite prime-support certificate](results/erdos-889/README.md#finite-prime-support-certificate) | Written · [Checker](results/erdos-889/check.py) | [Screened](PRIOR-WORK.md#889-prime-support-certificate) |
| [Conditional Lean reduction for 330](results/erdos-889/README.md#lean-reduction-for-the-bound-at-330) | Conditional Lean · [Proof](results/erdos-889/lean/README.md) | [Screened](PRIOR-WORK.md#889-conditional-reduction) |

## [Orbit cycles and the width of exact catalysts for abelian p-extensions](results/orbit-width/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Exact width at a tight prime](results/orbit-width/README.md#exact-width-at-a-tight-prime) | Written · [Paper](results/orbit-width/paper.pdf) | [Believed novel](PRIOR-WORK.md#orbit-width-tight-width) |
| [One heavy orbit cycle](results/orbit-width/README.md#one-heavy-orbit-cycle) | Written · [Paper](results/orbit-width/paper.pdf) | [Believed novel](PRIOR-WORK.md#orbit-width-one-cycle) |
| [Uniform elementary abelian bounds](results/orbit-width/README.md#uniform-elementary-abelian-bounds) | Written · [Paper](results/orbit-width/paper.pdf) | [Believed novel](PRIOR-WORK.md#orbit-width-uniform-order) |
| [The subgroup flag construction](results/orbit-width/README.md#the-subgroup-flag-construction) | Written · [Paper](results/orbit-width/paper.pdf) | [Believed novel](PRIOR-WORK.md#orbit-width-flag-upper) |
| [An integer divisibility constraint](results/orbit-width/README.md#an-integer-divisibility-constraint) | Lean · [Proof](results/orbit-width/lean/clock/README.md) | [Screened](PRIOR-WORK.md#orbit-width-integer-clock) |
| [Crossing-level cost bound](results/orbit-width/README.md#crossing-level-cost-bound) | Written · [Paper](results/orbit-width/paper.pdf) | [Believed novel](PRIOR-WORK.md#orbit-width-moving-threshold) |
| [Balanced turns and slack](results/orbit-width/README.md#balanced-turns-and-slack) | Written · [Paper](results/orbit-width/paper.pdf) | [Screened](PRIOR-WORK.md#orbit-width-turn-balance) |
| [Bounds with small denominator slack](results/orbit-width/README.md#bounds-with-small-denominator-slack) | Written · [Paper](results/orbit-width/paper.pdf) | [Believed novel](PRIOR-WORK.md#orbit-width-deficit-interpolation) |
| [A finite bound for blocked translations](results/orbit-width/README.md#a-finite-bound-for-blocked-translations) | Written · [Paper](results/orbit-width/paper.pdf) | [Screened](PRIOR-WORK.md#orbit-width-blocked-translations) |
| [A rank bound for blocked translations](results/orbit-width/README.md#a-rank-bound-for-blocked-translations) | Written · [Paper](results/orbit-width/paper.pdf) | [Screened](PRIOR-WORK.md#orbit-width-rank-induction) |
| [A lower bound for annihilator degree](results/orbit-width/README.md#a-lower-bound-for-annihilator-degree) | Written · [Paper](results/orbit-width/paper.pdf) | [Screened](PRIOR-WORK.md#orbit-width-polynomial-carries) |

## [Two-tap filters over a radix ring](results/two-tap-grid/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Binary grid](results/two-tap-grid/README.md#binary-grid) | Written · [Paper](results/two-tap-grid/paper.pdf) | [Screened](PRIOR-WORK.md#two-tap-grid-binary-grid) |
| [Correction lower](results/two-tap-grid/README.md#correction-lower) | Written · [Paper](results/two-tap-grid/paper.pdf) | [Screened](PRIOR-WORK.md#two-tap-grid-correction-lower) |
| [Local rank](results/two-tap-grid/README.md#local-rank) | Lean lemma · [Proof](results/two-tap-grid/lean/lower/README.md) | [Screened](PRIOR-WORK.md#two-tap-grid-local-rank) |
| [Normalized grid](results/two-tap-grid/README.md#normalized-grid) | Lean lemma · [Proof](results/two-tap-grid/lean/normalized/README.md) | [Screened](PRIOR-WORK.md#two-tap-grid-normalized-grid) |
| [Rational grid](results/two-tap-grid/README.md#rational-grid) | Written · [Paper](results/two-tap-grid/paper.pdf) | [Screened](PRIOR-WORK.md#two-tap-grid-rational-grid) |
| [Tail weight](results/two-tap-grid/README.md#tail-weight) | Written · [Paper](results/two-tap-grid/paper.pdf) | [Screened](PRIOR-WORK.md#two-tap-grid-tail-weight) |

## [Locking thirteen L-trominoes in an eight-by-eight tray](results/rigid-trominoes/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Fifty](results/rigid-trominoes/README.md#fifty) | Written · [Paper](results/rigid-trominoes/paper.pdf) | [Screened](PRIOR-WORK.md#rigid-trominoes-fifty) |
| [Isolation](results/rigid-trominoes/README.md#isolation) | Lean lemma · [Proof](results/rigid-trominoes/lean/isolation/README.md) | [Screened](PRIOR-WORK.md#rigid-trominoes-isolation) |

## [The sharp threshold for primitive length multiplicities on closed hyperbolic surfaces](results/primitive-length-spectrum/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Structure at the critical scale](results/primitive-length-spectrum/README.md#structure-at-the-critical-scale) | Written with partial Lean verification · [Paper](results/primitive-length-spectrum/paper.pdf) | [Believed novel](PRIOR-WORK.md#primitive-length-structure) |

## [Abelian-twisted geodesic lengths](results/abelian-twisted-lengths/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Constant curvature](results/abelian-twisted-lengths/README.md#constant-curvature) | Written · [Paper](results/abelian-twisted-lengths/twisted.pdf) | [Believed novel](PRIOR-WORK.md#abelian-twists-at-constant-curvature) |
| [Every prescribed positive first Betti number](results/abelian-twisted-lengths/README.md#every-prescribed-positive-first-betti-number) | Written · [Paper](results/abelian-twisted-lengths/twisted.pdf) | [Believed novel](PRIOR-WORK.md#abelian-twists-at-positive-first-betti-number) |

## [Adjacency polynomial reconstruction](results/edge-vertex-polynomial-decks/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [The triangle and claw exception](results/edge-vertex-polynomial-decks/README.md#the-triangle-and-claw-exception) | [Lean](results/edge-vertex-polynomial-decks/lean/collision/README.md) · [Paper](results/edge-vertex-polynomial-decks/reconstruction.pdf) | [Believed novel](PRIOR-WORK.md#the-triangleclaw-polynomial-deck-exception) |

## [Minimal-time nonnegative controls at both ends](results/heat-boundary-impulses/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Uniqueness of the attaining pair](results/heat-boundary-impulses/README.md#uniqueness-of-the-attaining-pair) | [Lean](results/heat-boundary-impulses/lean/README.md) · [Paper](results/heat-boundary-impulses/paper.pdf) | [Believed novel](PRIOR-WORK.md#uniqueness-of-two-ended-heat-controls) |

## [de Branges Hermite series](results/de-branges-hermite/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [The endpoint with infinitely many nodes](results/de-branges-hermite/README.md#the-endpoint-with-infinitely-many-nodes) | Written · [Paper](results/de-branges-hermite/paper.pdf) | [Believed novel](PRIOR-WORK.md#the-de-branges-hermite-endpoint) |

## [Minimum-time nonnegative scalar control](results/nonnegative-control-impulses/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Nonuniqueness of the minimum-time measure](results/nonnegative-control-impulses/README.md#nonuniqueness-of-the-minimum-time-measure) | [Lean](results/nonnegative-control-impulses/lean/README.md) · [Paper](results/nonnegative-control-impulses/paper.pdf) | [Believed novel](PRIOR-WORK.md#nonuniqueness-in-minimum-time-nonnegative-control) |

## [Gaussian convolution and extreme rays](results/doubly-positive-extremals/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [The order-two real-zero criterion](results/doubly-positive-extremals/README.md#the-order-two-real-zero-criterion) | Written · [Paper](results/doubly-positive-extremals/paper.pdf) | [Believed novel](PRIOR-WORK.md#an-order-two-criterion-for-extremality) |
| [Paired sign shifts](results/doubly-positive-extremals/README.md#paired-sign-shifts) | Written · [Paper](results/doubly-positive-extremals/paper.pdf) | [Believed novel](PRIOR-WORK.md#extreme-rays-from-paired-sign-shifts) |

## [The positive Kohn spectrum of standard sphere quotients](results/kohn-spectrum/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Finite free unitary actions in complex dimension two](results/kohn-spectrum/README.md#finite-free-unitary-actions-in-complex-dimension-two) | Written · [Paper](results/kohn-spectrum/kohn.pdf) | [Believed novel](PRIOR-WORK.md#kohn-rigidity-for-free-unitary-actions-on-the-three-sphere) |
| [Equal-order divisor inversion](results/kohn-spectrum/README.md#equal-order-divisor-inversion) | [Lean infinite-test theorem](results/kohn-spectrum/lean/README.md) · [Paper](results/kohn-spectrum/kohn.pdf) | [Believed novel](PRIOR-WORK.md#equal-order-divisor-inversion) |
| [The bidegree obstruction](results/kohn-spectrum/README.md#the-bidegree-obstruction) | [Lean formula theorem](results/kohn-spectrum/lean/README.md) · [Paper](results/kohn-spectrum/kohn.pdf) | [Believed novel](PRIOR-WORK.md#the-kohn-bidegree-obstruction) |
| [Bidegree rigidity in real dimension five](results/kohn-spectrum/README.md#bidegree-rigidity-in-real-dimension-five) | Written · [Paper](results/kohn-spectrum/kohn.pdf) | [Believed novel](PRIOR-WORK.md#bidegree-rigidity-on-five-sphere-quotients) |
| [Finite determination with unknown order and dimension](results/kohn-spectrum/README.md#finite-determination-with-unknown-order-and-dimension) | Written · [Paper](results/kohn-spectrum/kohn.pdf) | [Believed novel](PRIOR-WORK.md#finite-determination-of-positive-kohn-multiplicities) |

## [Critical traces of a vibrating string](results/string-observation-traces/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Closure at the critical time](results/string-observation-traces/README.md#closure-at-the-critical-time) | Written · [Paper](results/string-observation-traces/paper.pdf) | [Believed novel](PRIOR-WORK.md#uniform-string-trace-closure-at-the-critical-time) |
| [Sharp approximation cost](results/string-observation-traces/README.md#sharp-approximation-cost) | Written · [Paper](results/string-observation-traces/paper.pdf) | [Believed novel](PRIOR-WORK.md#sharp-amplitude-cost-for-string-traces) |

## [The energy of a prolate test for the Weil quadratic form](results/weil-prolate/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Fixed-index parity upper bounds](results/weil-prolate/README.md#fixed-index-parity-upper-bounds) | Written · [Paper](results/weil-prolate/weil.pdf) | [Believed novel](PRIOR-WORK.md#single-logarithm-parity-upper-bounds) |

## [Divisor rank on expanders](results/graph-divisor-expansion/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Orientation rank and directed cutwidth](results/graph-divisor-expansion/README.md#orientation-rank-and-directed-cutwidth) | Written · [Paper](results/graph-divisor-expansion/expansion.pdf) | [Believed novel](PRIOR-WORK.md#orientation-rank-and-directed-cutwidth) |

## [Moment counterexamples for quasi-infinitely divisible laws](results/quasi-levy-moments/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Weight classification and matching Fourier jets](results/quasi-levy-moments/README.md#weight-classification-and-matching-fourier-jets) | Written · [Paper](results/quasi-levy-moments/paper.pdf) | [Believed novel](PRIOR-WORK.md#weight-classification-and-matching-fourier-jets) |

## [Optimal Lebesgue curvature](results/optimal-lebesgue/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Sharp remainder for the minimum Lebesgue constant](results/optimal-lebesgue/README.md#sharp-remainder-for-the-minimum-constant) | Written · [Paper](results/optimal-lebesgue/paper.pdf) | [Believed novel](PRIOR-WORK.md#sharp-remainder-for-the-minimum-lebesgue-constant) |
| [Minimizing node and weight profiles](results/optimal-lebesgue/README.md#minimizing-node-and-weight-profiles) | Written · [Paper](results/optimal-lebesgue/paper.pdf) | [Believed novel](PRIOR-WORK.md#profiles-of-minimizing-interpolation-nodes) |
| [Eventual curvature transition](results/optimal-lebesgue/README.md#eventual-curvature-transition) | Written · [Paper](results/optimal-lebesgue/paper.pdf) | [Believed novel](PRIOR-WORK.md#eventual-optimal-grid-curvature-transition) |

## [Stability of perturbed projections with unbounded intersection](results/alternating-stability/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Stable projections without global regularity](results/alternating-stability/README.md#stable-projections-without-global-regularity) | [Lean](results/alternating-stability/lean/README.md) · [Paper](results/alternating-stability/paper.pdf) | [Believed novel](PRIOR-WORK.md#stable-projections-without-global-regularity) |

## [Gaussian quadrature for Freud and logistic weights](results/gauss-freud-logistic/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Exact bulk constants](results/gauss-freud-logistic/README.md#exact-bulk-constants) | Written · [Paper](results/gauss-freud-logistic/paper.pdf) | [Believed novel](PRIOR-WORK.md#exact-bulk-constants-for-gaussian-quadrature) |
| [Exact endpoint constants](results/gauss-freud-logistic/README.md#exact-endpoint-constants) | Written · [Paper](results/gauss-freud-logistic/paper.pdf) | [Believed novel](PRIOR-WORK.md#exact-endpoint-constants-for-gaussian-quadrature) |

## [Sharp subspace concentration for higher cone-volume measures](results/sun-xiong-concentration/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Optimality and nonattainment](results/sun-xiong-concentration/README.md#optimality-and-nonattainment) | Written · [Paper](results/sun-xiong-concentration/paper.pdf) | [Believed novel](PRIOR-WORK.md#sharpness-and-nonattainment-for-higher-cone-volume-measures) |

## [Optimal integration from prescribed Gaussian samples](results/gauss-sample-radius/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Exact endpoint radii](results/gauss-sample-radius/README.md#exact-endpoint-radii) | Written · [Paper](results/gauss-sample-radius/paper.pdf) | [Believed novel](PRIOR-WORK.md#exact-endpoint-radii-at-gaussian-nodes) |
| [Maximizer transition](results/gauss-sample-radius/README.md#maximizer-transition) | Written · [Paper](results/gauss-sample-radius/paper.pdf) | [Believed novel](PRIOR-WORK.md#the-freud-profile-maximizer-transition) |
| [High-smoothness transition](results/gauss-sample-radius/README.md#high-smoothness-transition) | Written · [Paper](results/gauss-sample-radius/paper.pdf) | [Believed novel](PRIOR-WORK.md#the-high-smoothness-freud-transition) |

## [An invariance principle and diffusive escape for reversible Markov chains](results/reversible-clt/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Moving window criterion](results/reversible-clt/README.md#moving-window-criterion) | Written · [Paper](results/reversible-clt/reversible.pdf) | [Believed novel](PRIOR-WORK.md#a-moving-window-criterion-for-reversible-chains) |
| [Spectral necessity](results/reversible-clt/README.md#spectral-necessity) | Written · [Paper](results/reversible-clt/reversible.pdf) | [Believed novel](PRIOR-WORK.md#spectral-necessity-for-one-reversible-observable) |
| [Adjacent average reduction](results/reversible-clt/README.md#adjacent-average-reduction) | Written · [Paper](results/reversible-clt/reversible.pdf) | [Believed novel](PRIOR-WORK.md#adjacent-averages-of-reversible-observables) |
| [Conditional Fourier escape](results/reversible-clt/README.md#conditional-fourier-escape) | Written · [Paper](results/reversible-clt/reversible.pdf) | [Believed novel](PRIOR-WORK.md#conditional-diffusive-escape-for-reversible-chains) |
| [Functional convergence](results/reversible-clt/README.md#functional-convergence) | Written · [Paper](results/reversible-clt/reversible.pdf) | [Believed novel](PRIOR-WORK.md#functional-convergence-from-adjacent-averages) |

## [Mixed volume concentration in three dimensions](results/mixed-volume-concentration/README.md)

| Result | Evidence | Novelty |
|---|---|---|
| [Plane concentration with homothetic projections](results/mixed-volume-concentration/README.md#plane-concentration-with-homothetic-projections) | Written · [Plane paper](results/mixed-volume-concentration/planes.pdf) | [Believed novel](PRIOR-WORK.md#plane-concentration-for-matched-projections) |

## [Endpoint duality on a periodic spline grid](results/feec-duality/README.md)

| Note | Evidence | Novelty |
|---|---|---|
| [Physical kernel expansion](results/feec-duality/README.md#physical-kernel) | Written with [a Lean norm lemma](results/feec-duality/lean/README.md) | [Screened](PRIOR-WORK.md#feec-duality-physical-kernel) |

## [Starting values for BDF-ADI on the periodic heat equation](results/bdf-adi-heat/README.md)

| Note | Evidence | Novelty |
|---|---|---|
| [Third-order transient and starting values](results/bdf-adi-heat/README.md#third-window) | Written | [Screened](PRIOR-WORK.md#bdf-adi-heat-third-window) |
| [Diagonal growth at orders four through six](results/bdf-adi-heat/README.md#diagonal-growth) | Written | [Screened](PRIOR-WORK.md#bdf-adi-heat-diagonal-growth) |

## [Direct elements on convex polyhedra](results/direct-serendipity/README.md)

| Note | Evidence | Novelty |
|---|---|---|
| [Greedy factor in the upper stability bound](results/direct-serendipity/README.md#greedy-bound) | Written | [Screened](PRIOR-WORK.md#direct-serendipity-greedy-bound) |
| [Interior measurement budget and lower bound](results/direct-serendipity/README.md#interior-obstruction) | Written | [Screened](PRIOR-WORK.md#direct-serendipity-interior-obstruction) |

## [Separation and failure counts for Jacobi NAG nodes](results/nag-jacobi/README.md)

| Note | Evidence | Novelty |
|---|---|---|
| [All-order classification and failure counts](results/nag-jacobi/README.md#failure-counts) | Written | [Believed novel](PRIOR-WORK.md#nag-jacobi-failure-counts) |

## [Degree dependence of the isogeometric Taylor-Hood stability constant](results/spline-corner/README.md)

| Note | Evidence | Novelty |
|---|---|---|
| [Refining grids at maximal common smoothness](results/spline-corner/README.md#refined-grids) | Written | [Screened](PRIOR-WORK.md#spline-corner-refined-grids) |

## [Steady singularity of the consistent splitting equations](results/consistent-splitting/README.md)

| Note | Evidence | Novelty |
|---|---|---|
| [Boundary-load prescription](results/consistent-splitting/README.md#prescribe) | Written | [Believed novel](PRIOR-WORK.md#consistent-splitting-prescribe) |
| [Nested dense spaces with singular steady systems](results/consistent-splitting/README.md#nested) | Written | [Believed novel](PRIOR-WORK.md#consistent-splitting-nested) |
