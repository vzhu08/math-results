# Results by subject

[Featured results](../README.md) · [Companion results](../COMPANIONS.md) · [Conjectures](../conjectures/README.md) · [Observations](../observations/README.md) · [Versions](../VERSIONS.md) · [Novelty and prior work](../PRIOR-WORK.md)

[Algebraic combinatorics](#algebraic-combinatorics) · [Graph theory](#graph-theory) · [Coding theory](#coding-theory) · [Probability](#probability) · [Automata and sequences](#automata-and-sequences) · [Additive number theory](#additive-number-theory) · [Arithmetic and Diophantine approximation](#arithmetic-and-diophantine-approximation) · [Analysis and quadrature](#analysis-and-quadrature) · [Convex geometry](#convex-geometry) · [Computational complexity](#computational-complexity)

**Lean** links to formal statements checked by the Lean kernel. **Partial Lean** covers specific lemmas of a longer argument. **Written** marks a proposed proof without formal verification. **Checks** links to reproducible calculations. Supplements may have different evidence from the main theorem. See the [verification guide](../VERIFY.md) for instructions.

Each [novelty assessment](../PRIOR-WORK.md) applies only to the claim described in the linked comparison. **Screened** means we reserve judgment on novelty.

## Algebraic combinatorics

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Hyperpfaffian minors](hyperpfaffian-duality/README.md) | **Aboud, Belbachir and Luque, Conjecture 4.4.** A negative term at eight families and blocks of size two refutes the proposed square identity. | [Partial Lean](hyperpfaffian-duality/AstraLive/Solution.lean) · [Checks](hyperpfaffian-duality/check.py) · [Paper](hyperpfaffian-duality/paper.pdf) | [Believed novel](../PRIOR-WORK.md#complementary-hyperpfaffian-minors) |

## Graph theory

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Strict primality](strict-prime-mpf/README.md) | **Bose et al., Open Problem 1.** Strict-Prime-MPF is DP-complete even on connected triangle-free graphs with just four distinct degrees. | Written proof · [Lean degree rigidity](strict-prime-mpf/AstraLive/Degrees.lean) · [Paper](strict-prime-mpf/paper.pdf) · [Checks](strict-prime-mpf/check.py) | [Believed novel](../PRIOR-WORK.md#strict-primality-for-graph-matrix-products) |
| [Prescribed graph factors](prescribed-factor/README.md) | **Bose et al., Open Problem 8.** NP-complete even for a cubic bipartite prescribed factor and a complete bipartite target of rank two. Polynomial time at maximum degree two. Fixed-parameter algorithm in the nullity. | Written complexity proof · [Lean matrix equivalence](prescribed-factor/AstraLive/Complete.lean) · [Paper](prescribed-factor/paper.pdf) · [Code](prescribed-factor/reduction.py) | [Believed novel](../PRIOR-WORK.md#graph-matrix-products-with-a-prescribed-factor) |
| [Middle levels in equal blocks](middle-levels/README.md) | **Proposed solution to P24.** A 3,355-byte C++ program generates a middle levels Gray code in constant amortized time per flip and computes the successor of an arbitrary word in linear time. | [Lean joining theorem](middle-levels/AstraLive/Solution.lean) · [C++](middle-levels/middle.cpp) · [Checks](middle-levels/check.cpp) | [Believed novel](../PRIOR-WORK.md#middle-levels-in-equal-blocks) |
| [Eulerian orientations](eulerian-orientations/README.md) | **Proposed proof.** For every fixed even degree at least four, [a lower bound](eulerian-orientations/CONJECTURE-A.md) with coefficient √(d/2) times the one in Conjecture A of Srimani, Verstraete and Yang, including pseudographs. [Greedy examples](eulerian-orientations/GREEDY.md) leave a factor of √2. The project also treats arbitrary even degrees, circuit moments and [random routings](eulerian-orientations/ROUTING.md). | [Partial Lean and finite checks](eulerian-orientations/README.md#verification) | [Believed novel](../PRIOR-WORK.md#eulerian-orientations) |
| [Ternary distance-three triangles](ternary-triangles/README.md) | Density at most 311/1944 plus a vanishing error for a subset of the ternary cube with no three words at pairwise distance three. Whether the density tends to zero remains open. | [Computer-assisted proof and two Lean lemmas](ternary-triangles/README.md#verification) | [Believed novel](../PRIOR-WORK.md#ternary-triangles) |
| [Random graph alignment](graph-alignment/README.md) | **Proposed proof.** One deterministic O(n² log n) algorithm achieves asymptotically optimal edge overlap with high probability for independent G(n,p) when np tends to infinity and np² = o(log n). Separate results cover [constant average degree](graph-alignment/FORESTS.md), [regular graph surplus](graph-alignment/REGULAR.md), [critical and dense thresholds](graph-alignment/THRESHOLD.md), and [canonical labeling](graph-alignment/CANONICAL.md) including [worst-case loss](graph-alignment/WORST.md). | [Partial Lean](graph-alignment/CHECKS.md) · [Checks](graph-alignment/check.py) · [Alternative Lean proof of the known finite labeling theorem](graph-alignment/LABEL-CHECKS.md) | [Believed novel](../PRIOR-WORK.md#sparse-graph-alignment) |
| [Monotone binary trees](monotone-tree/README.md) | The minimum dimension is within one of the counting bound at all sufficiently large depths, even with one bit per edge. Exact dimensions through depth 20. | [Partial Lean](monotone-tree/VERIFICATION.md) · [Checks](monotone-tree/FINITE.md) | [Believed novel](../PRIOR-WORK.md#monotone-binary-trees) |
| [Independent sets in caterpillars and trees](independent-set-counts/README.md) | Distinct independent-set counts have density zero for caterpillars. For all trees, their lower growth exponent is at least 13/20. | [Lean](independent-set-counts/VERIFICATION.md) · [Checks](independent-set-counts/check.py) | [Screened](../PRIOR-WORK.md#independent-sets) |
| [Subtree polynomials and tree reliability](subtree-polynomials/README.md) | Trees of maximum degree at most four can realize any finite set of rational reliability intersections in (0,1). A 30-vertex pair defeats reconstruction from local counts. A [33-vertex tree](subtree-polynomials/INFLECTIONS.md) refutes the Brown–Mol inflection conjecture. | [Lean and exact checks](subtree-polynomials/VERIFICATION.md) | [Screened](../PRIOR-WORK.md#subtree-polynomials) |
| [Four-cycles versus stars](cycle-star/README.md) | Proposed exact Ramsey numbers for infinitely many stars with three more leaves than an odd square (Erdős 552). | [Partial Lean](cycle-star/VERIFICATION.md) · [Checks](cycle-star/check.py) | [Screened](../PRIOR-WORK.md#four-cycles-and-stars) |

## Coding theory

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Propelinear subgroup codes](propelinear-codes/README.md) | **Bailera, Crnković and Švob, Conjecture 5.5 and Problem 8.3.** Exact support-overlap identity and strict improvement over binary subspace codes for every allowed triple. | Written proof · [Lean orbit formula](propelinear-codes/AstraLive/Orbit.lean) · [Paper](propelinear-codes/paper.pdf) · [Checks](propelinear-codes/check.py) | [Believed novel](../PRIOR-WORK.md#binary-propelinear-subgroup-codes) |

## Probability

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Co-training from low-rank pairs](cotrain/README.md) | Efficient learning under a strict relaxation of conditional independence. A fixed rank bound on a positive semidefinite pair law allows hidden groups and optimal passive label complexity. | [Written proof](cotrain/README.md) · [Partial Lean](cotrain/AstraLive/Solution.lean) · [Checks](cotrain/check.py) | [Believed novel](../PRIOR-WORK.md#co-training-from-low-rank-pairs) |
| [Two stochastic Weiss conditions](weiss/README.md) | Proposed counterexample to [Conjecture 5.3 (2012)](https://files.ele-math.com/articles/oam-06-50.pdf#page=23). Rank-one noise passes the uniform resolvent test but has no invariant probability. The later square function test detects the failure. | [Written proof](weiss/README.md#inverse-powers-and-invariant-probability) · [Partial Lean](weiss/AstraLive/Separation.lean) · [Spectral criterion](weiss/BANDS.md) | [Screened](../PRIOR-WORK.md#two-stochastic-weiss-conditions) |
| [Sliding occupation counts](sliding-windows/README.md) | Uniform lower bound $\gamma/(20mn)$ on the projected count gap. Includes sparse and periodic kernels. The exact infimum remains open for three or more states. | [Proof](sliding-windows/UNIVERSAL.md) and [partial Lean and checks](sliding-windows/README.md#verification) | [Believed novel](../PRIOR-WORK.md#uniform-window-gaps) |
| [Limits of covariance tests](higher-fkg/README.md) | A neighborhood of three-bit laws passes the matrix test but contains no limit of increasing images of independent bits. Proposed counterexample to Gladkov's Conjecture 5.5.1. | [Argument](higher-fkg/CUBE.md) and [partial Lean and checks](higher-fkg/README.md#verification) | [Believed novel](../PRIOR-WORK.md#neighborhood-realizability) |
| [Exactly one rare label](rare-events/README.md) | Kahn’s sharp asymptotic for monotone CNFs of sublogarithmic clause width, with a bound in terms of the probability of avoiding all labels. | [Argument](rare-events/ONE.md) and [Lean thinning and checks](rare-events/README.md#verification) | [Believed novel](../PRIOR-WORK.md#one-rare-increasing-event) |
| [Rare counts with limited input reuse](rare-counts/README.md) | Every limit at bounded mean is compound Poisson with jumps at most the fixed number of uses of an input. Includes a growing-reuse case of Kahn’s conjecture. | [Proof](rare-counts/READ-K.md) and [partial Lean and checks](rare-counts/README.md#verification) | [Believed novel](../PRIOR-WORK.md#limits-under-bounded-reuse) |
| [Normal approximation for group counts](occupancy/README.md) | Optimal variance order for distinct labels with arbitrary dependence inside bounded groups. Includes joint frequency counts. | [Proof](occupancy/RATE.md) and [partial Lean and checks](occupancy/README.md#verification) | [Believed novel](../PRIOR-WORK.md#group-occupancy-rates) |

## Automata and sequences

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Transducer atoms](transducer-atoms/README.md) · [PDF](transducer-atoms/note.pdf) | A continuum of pairwise incomparable noncomputable atoms answers both parts of Open Problem 5 of Endrullis, Klop and Bakhshi. | [Lean](transducer-atoms/proof/Atoms/Noncomputable.lean) | [Screened](../PRIOR-WORK.md#transducer-atoms) |
| [Asymmetry in separating words](word-separation/README.md) | The coefficient in the exponential lower bound for equal-length binary words increases from Borisov's $1/8$ to $1/2$. | [Lean](word-separation/VERIFICATION.md) | [Known in part](../PRIOR-WORK.md#separating-words) |
| [Degrees of infinite streams](stream-extensions/README.md) | A transducer atom in every Turing degree, restricted minimal covers and a prime-set obstruction. | Written | [Screened](../PRIOR-WORK.md#other-stream-degrees) |
| [Polynomial transducer degrees](polynomial-streams/README.md) | Decision procedures for polynomial equivalence in every order and for comparison below a pure power. | Written · [Checks](polynomial-streams/compare.py) | [Screened](../PRIOR-WORK.md#other-stream-degrees) |
| [Shifted Hankel determinants](hankel-folding/README.md) | An extension of the regular seven-letter result to arbitrary folding instructions and a minimum in a restricted class. | Written · [Checks](hankel-folding/check.py) | [Believed novel](../PRIOR-WORK.md#hankel-determinants) |

## Additive number theory

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Fibonacci density](fibonacci-density/README.md) | **Chu, Question 3.3.** The least asymptotic proportion of non-Fibonacci entries in sets with more sums than differences is one half. A quantitative bound holds for every lacunary sequence. | [Lean construction](fibonacci-density/AstraLive/Solution.lean) · [Paper](fibonacci-density/paper.pdf) | [Believed novel](../PRIOR-WORK.md#sharp-fibonacci-density) |
| [Progression colorings](progression-coloring/README.md) | A proposed upper bound of $\exp(C(\log N)^{7/8}(\log\log N)^{5/8})$ colors for Erdős 160 and all fixed spans. A separate construction partitions cyclic groups into uniform sets free of four-term progressions. | [Partial Lean](progression-coloring/VERIFICATION.md) · [Checks](progression-coloring/check.py) | [Screened](../PRIOR-WORK.md#progression-colorings) |
| [Sums from an additive basis](additive-basis/README.md) | A proposed basis with at most $C\log n/(\log\log n)^2$ ordered representations of every sufficiently large integer. Erdős 28 remains open. | [Partial Lean](additive-basis/VERIFICATION.md) · [Checks](additive-basis/check.py) | [Believed novel](../PRIOR-WORK.md#additive-bases) |
| [A range obstruction for representation functions](representation-range/README.md) | Three summands suffice for a counterexample to the proposed range extension after Táfula’s Theorem 1.4. | [Lean](representation-range/VERIFICATION.md) | [Screened](../PRIOR-WORK.md#representation-ranges) |
| [Prescribed representation profiles](representation-profiles/README.md) | Prescribed relative asymptotics for slowly varying $g$ with $\log n/\log_3 n=o(g(n))$ and $g(n)=O(\log n)$. Here $\log_3$ is the third iterated logarithm. | Written | [Screened](../PRIOR-WORK.md#prescribed-profiles) |
| [Cyclic sums and progression tests](cyclic-sum-counts/README.md) | A finite lemma for Erdős 66 combining nearly flat sum counts with simultaneous progression bounds. | Written | [Screened](../PRIOR-WORK.md#cyclic-sums) |

## Arithmetic and Diophantine approximation

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Lucas terms in prescribed square classes](residue-orbits/README.md) | With odd parameters or unit second parameter, positive discriminant and the stated coprimality conditions, the index is at most twelve times the squarefree part squared. The constant is attained. | [Written proof](residue-orbits/INDICES.md) and [checks](residue-orbits/README.md#verification) | [Believed novel](../PRIOR-WORK.md#lucas-index-bound) |
| [Counting distinct Lucas values](lucas-values/README.md) | **Proposed proof** of the expected lower bound at every fixed index from five on. Asymptotic counts for all indices from six on, including expansions for unions. | [Proof](lucas-values/COUNT.md), [collision estimates](lucas-values/ROWS.md) and [Lean fifth-term bound](lucas-values/README.md#verification) | [Believed novel](../PRIOR-WORK.md#counting-lucas-values) |
| [Exceptional small terms in binary recurrences](binary-growth/README.md) | At most one large-index exception over all starts per nonreal recurrence. At most order $(1+\log X)^2$ exceptional coefficient pairs with $B\le X$ for each fixed start. | [Uniqueness](binary-growth/GROWTH.md), [counting proof](binary-growth/ARCS.md) and [checks](binary-growth/README.md#verification) | [Believed novel](../PRIOR-WORK.md#small-terms-with-nonreal-roots) |
| [Sums of adjacent products](sun-products/README.md) | Exact scores for every prescribed final entry. Sun’s unique power of two occurs for all sufficiently large orders and from 5 through 2^1000000. | [Partial Lean](sun-products/VERIFICATION.md) · [Checks](sun-products/check.py) | [Screened](../PRIOR-WORK.md#adjacent-products) |
| [Unitary perfect numbers](unitary-perfect/README.md) | A search through 10¹⁰⁰, an exclusion for two repeated squares, a sieve and a partial certificate at exponent 18 (Erdős 1052). | [Partial Lean](unitary-perfect/VERIFICATION.md) · [Searches](unitary-perfect/SIZE.md#verification) | [Screened](../PRIOR-WORK.md#unitary-perfect-numbers) |
| [Weird numbers with two odd primes](weird-numbers/README.md) | A formal proof of a strengthened Iannucci bound, an enumeration through k = 23 and sieve estimates. | [Lean](weird-numbers/VERIFICATION.md) · [Counts](weird-numbers/counts.csv) | [Screened](../PRIOR-WORK.md#weird-numbers) |
| [Finite Pierce expansions](pierce-expansions/README.md) | An argument for 19/65 plus epsilon. [Davies](https://hexagonmath.org/pdf/2612.01539v1#page=1) gives a stronger quarter-power bound up to subpower factors. | [Partial Lean](pierce-expansions/VERIFICATION.md) | [Screened](../PRIOR-WORK.md#pierce-expansions) |
| [A finite-prime tangent test](totient-tangents/README.md) | Alternative derivation of a previously stated criterion for the derivative of the totient-ratio distribution (Erdős 50). | Written | [Known](../PRIOR-WORK.md#totient-tangents) |
| [Function-field Littlewood exceptional sets](littlewood/README.md) | Infinite logarithmic Hausdorff dimension for every odd finite field by descent from extensions. | [Lean](littlewood/VERIFICATION.md) | [Screened](../PRIOR-WORK.md#function-field-littlewood) |

## Analysis and quadrature

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Hereditary families](hereditary-packing/README.md) | **Araújo et al., Question 11.4.** Distance one is attained on every infinite set exactly when the minimum ranks on further infinite subsets each have a single Cantor term. | [Lean packing criterion](hereditary-packing/AstraLive/Distance.lean) · [Paper](hereditary-packing/paper.pdf) | [Believed novel](../PRIOR-WORK.md#distance-one-and-ordinal-ranks) |
| [Marcinkiewicz blocks](marcinkiewicz-weights/README.md) | **Araújo et al., Question 11.1.** Distance one from the summability domain holds exactly for unbounded nondecreasing weights, even for functionals that do not attain their norms. | [Lean distance theorem](marcinkiewicz-weights/AstraLive/Solution.lean) · [Paper](marcinkiewicz-weights/paper.pdf) | [Believed novel](../PRIOR-WORK.md#distance-one-without-concavity) |
| [Weighted uniform recurrence](weighted-uniform-recurrence/README.md) | **Li, Ruan and Yang, Question 3.13.** A single backward shift characterizes universal removal of weights. A limit test suffices when consecutive ratios converge. | Written proof · [Lean shift criterion](weighted-uniform-recurrence/AstraLive/Solution.lean) · [Paper](weighted-uniform-recurrence/paper.pdf) | [Believed novel](../PRIOR-WORK.md#removing-weights-from-uniform-recurrence) |
| [Numerical radius of subdiagonal algebras](subdiagonal-radius/README.md) | **Pokhriyal, Question 6.6.** The product index gives the exact radius in every semifinite subdiagonal algebra, including type II. A partial isometry attains the nontrivial finite-index bounds. | Written proof · [Lean shift](subdiagonal-radius/AstraLive/Shift.lean) · [Lean scaling](subdiagonal-radius/AstraLive/Solution.lean) · [Paper](subdiagonal-radius/paper.pdf) | [Believed novel](../PRIOR-WORK.md#numerical-radius-of-subdiagonal-algebras) |
| [Persistence and finite dimension](operator-persistence/README.md) | **Morales and Villavicencio's Conjecture 1.** A complex Banach space admits a persistent linear isomorphism exactly when it is finite-dimensional. Every shadowing linear isomorphism in infinite dimension has arbitrarily close homeomorphisms without bounded two-sided orbits. | Written proof · [Lean translation lemma](operator-persistence/AstraLive/Avoid.lean) · [Lean conditional perturbation](operator-persistence/AstraLive/Conjugacy.lean) · [Preprint](operator-persistence/paper.pdf) | [Believed novel](../PRIOR-WORK.md#persistence-of-linear-operators) |
| [The triangular Wiener coefficient](triangular-wiener/README.md) | **Pokhriyal’s Question 7.7.** The first-superdiagonal shift is optimal in every dimension. A unique positive recurrence gives the sharp value for interior traces in dimension at least two. | [Lean](triangular-wiener/AstraLive/Solution.lean) · [Preprint](triangular-wiener/paper.pdf) | [Believed novel](../PRIOR-WORK.md#the-wiener-coefficient-of-triangular-contractions) |
| [Quartic Freud recurrence](nevai/README.md) | Uniqueness for every real parameter holds exactly at nonpositive starting boundaries. At boundary 1 and parameter −150, three positive solutions coexist. | Written classification · [Lean counterexample](nevai/AstraLive/Shooting.lean) · [Checks](nevai/CHECKS.md) | [Believed novel](../PRIOR-WORK.md#the-quartic-freud-recurrence) |
| [Alternating least squares with fixed ties](slice-als/README.md) | Proposed solution to [COLT 2026 Problem 2](https://proceedings.mlr.press/v336/arvanitakis26a.html) for scheduled ALS. A structured random start and fixed tie rules give exact tensor recovery at width 5r−1. | Written · [Lean step](slice-als/AstraLive/Transfer.lean) · [Lean interpolation](slice-als/AstraLive/Diagonal.lean) · [Checks](slice-als/check.py) | [Believed novel](../PRIOR-WORK.md#alternating-least-squares-with-fixed-ties) |
| [Derivative sampling at Gauss nodes](gauss-sampling/README.md) | A sharp bound for polynomials with derivative samples at Gauss nodes and an inequality for two evaluation points. | [Lean](gauss-sampling/VERIFICATION.md) · [Checks](gauss-sampling/check_moments.py) | [Screened](../PRIOR-WORK.md#derivative-sampling) |
| [Gauss–Legendre nodes and weights](legendre-bounds/README.md) | Proposed proofs of López Pouso–Segura Conjectures 1 and 6 and corrected sharp estimates. | Written · [Checks](legendre-bounds/check.py) | [Screened](../PRIOR-WORK.md#gauss-legendre-inequalities) |

## Convex geometry

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Soifer's six class](soifer/README.md) | A three-chord criterion for a given convex figure to admit five points with all ten triangle areas greater than one quarter of the figure's area. | Written · [Partial Lean](soifer/AstraLive/Solution.lean) · [Checks](soifer/CHECKS.md) | [Screened](../PRIOR-WORK.md#soifers-six-class) |

## Computational complexity

| Note | Contribution | Evidence | Novelty |
|---|---|---|---|
| [Surjectivity onto the plane](relu-plane/README.md) | **Myrisiotis's Open Problem 1.** Deciding surjectivity with one hidden ReLU layer and two outputs is Π₂ᴾ-complete even with hidden fan-in three and integer parameters bounded by four. Input dimension varies. | Written complexity proof · [Lean reduction](relu-plane/AstraLive/Solution.lean) · [Preprint](relu-plane/paper.pdf) · [Code](relu-plane/network.py) | [Believed novel](../PRIOR-WORK.md#surjectivity-onto-the-plane) |

## December 15 studies

| Study | Scope | Evidence | Novelty |
|---|---|---|---|
| [Restricted runs in three-row tableaux](young-runs/README.md) | Neither the no-singleton count nor the odd-run count satisfies any eventual polynomial recurrence. Conjectures 1a and 1b of Kauers and Zeilberger. | [Lean](young-runs/VERIFICATION.md) · [Paper](young-runs/KZ-1a-1b.pdf) | [Believed novel](../PRIOR-WORK.md#restricted-tableau-runs) |
| [Ternary formula periods](ternary-periods/README.md) | Every cycle has length at most $2^n$. The proof also gives a face packing theorem for finite abelian groups. | Lean | [Screened](../PRIOR-WORK.md#ternary-periods) |
| [Absolute two-step gaps in permutations](absolute-gap/README.md) | A second derivation of the known order-24 recurrence for A110128. | Written · Lean transfer lemma · checks | [Known in part](../PRIOR-WORK.md#absolute-gap-permutations) |
| [Kimberling 23 and recurrent subsequences](kimberling-23/README.md) | Characterization for all real slopes, allowing complex recurrence coefficients. Earlier solution credited. | Lean · checks | [Known in part](../PRIOR-WORK.md#special-numbers) |
| [Kimberling 12 and the product table](kimberling-12/README.md) | Each axis has upper logarithmic density at most $13/42$. Bounded gaps remain undecided. | Written | [Screened](../PRIOR-WORK.md#prime-separator-array) |
| [Rise sums in Kimberling’s walk](kimberling-coverage/README.md) | If the total rise length divided by the square of the rise count has liminf below $195/292$, every positive position is visited. This hypothesis remains open. | Written · Lean inequalities · finite tests | [Screened](../PRIOR-WORK.md#rise-sums) |
| [Two diagonal limits for squares of cubes](cube-diagonals/README.md) | Order six with distinct positive rational cubes and row and column sum six. Both diagonals can approach six as all the roots approach one. Exact equality remains open here. | Written · integer example | [Screened](../PRIOR-WORK.md#cube-diagonals) |
| [Six cycles in sum-product squares](sum-product-cycles/README.md) | Order six, three shared labels and twelve factors in six pairs. Equal use of each pair on every line precludes a solution even over positive reals. | Written · exact computation | [Screened](../PRIOR-WORK.md#balanced-cycles) |
| [Sun’s series for $90/\pi$](sun-series/README.md) | An alternative residue proof with two rational certificates. | Written · checks | [Known](../PRIOR-WORK.md#sun-series) |
| [Finite certificates for the Collatz game](collatz-game/README.md) | Forced peak and depth for a family of roots under a label hypothesis, with explicit examples. | Lean inequalities · written interpretation | [Screened](../PRIOR-WORK.md#game-certificates) |
| [Random signs and excess halvings](random-collatz/README.md) | On paths avoiding 1, cumulative excess almost surely outgrows every power of the logarithm. | Written | [Screened](../PRIOR-WORK.md#random-signs) |
| [Solid tableaux of shape $(3,1)$ times a chain](solid-tableaux/README.md) | The count is odd exactly when $3(n+1)$ has two ones in binary. Nonholonomicity remains unsettled. | Written induction · finite certificate | [Screened](../PRIOR-WORK.md#solid-tableau-parity) |
