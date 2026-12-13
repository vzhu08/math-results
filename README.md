# Mathematical results

Research directed by **Vincent Zhu**. These AI-assisted research notes include proofs, counterexamples, partial results and computational evidence. Each note identifies the question, the contribution and its limits.

[Graph theory](#graph-theory) · [Automata and sequences](#automata-and-sequences) · [Additive number theory](#additive-number-theory) · [Arithmetic and Diophantine approximation](#arithmetic-and-diophantine-approximation) · [Analysis and quadrature](#analysis-and-quadrature)

**Lean** links to formal statements checked by the Lean kernel. **Partial Lean** covers specific lemmas of a longer argument. **Written** marks a proposed proof without formal verification. **Checks** links to reproducible calculations. Supplements may have different evidence from the main theorem.

[Companion results](COMPANIONS.md) · [Verification guide](VERIFY.md) · [Version history and citation](VERSIONS.md)

## Graph theory

| Note | Contribution | Evidence |
|---|---|---|
| [Node reliability](results/node-reliability/README.md) · [PDF](results/node-reliability/note.pdf) | A 33-vertex tree has three inflection points. This holds for every larger singly subdivided star. | [Lean](NodeReliability.lean) · [Exact checks](results/node-reliability/README.md#reproducing-the-tables) |
| [Random graph alignment](results/graph-alignment/README.md) | One deterministic O(n² log n) algorithm achieves asymptotically optimal edge overlap with high probability for independent G(n,p) when np tends to infinity and np² = o(log n). Separate results cover [constant average degree](results/graph-alignment/FORESTS.md), [regular graph surplus](results/graph-alignment/REGULAR.md), [critical and dense thresholds](results/graph-alignment/THRESHOLD.md), and [canonical labeling](results/graph-alignment/CANONICAL.md) including [worst-case loss](results/graph-alignment/WORST.md). | [Partial Lean](results/graph-alignment/CHECKS.md) · [Checks](results/graph-alignment/check.py) · [Alternative Lean proof of the known finite labeling theorem](results/graph-alignment/LABEL-CHECKS.md) |
| [Monotone binary trees](results/monotone-tree/README.md) | The minimum dimension is within one of the counting bound at all sufficiently large depths, even with one bit per edge. Exact dimensions through depth 20. | [Partial Lean](results/monotone-tree/VERIFICATION.md) · [Checks](results/monotone-tree/FINITE.md) |
| [Independent sets in caterpillars and trees](results/independent-set-counts/README.md) | Distinct independent-set counts have density zero for caterpillars. For all trees, their lower growth exponent is at least 13/20. | [Lean](results/independent-set-counts/VERIFICATION.md) · [Checks](results/independent-set-counts/check.py) |
| [Subtree polynomials and node reliability](results/subtree-polynomials/README.md) | Two trees of maximum degree at most four can realize any finite set of rational reliability intersections in (0,1). A pair of 30-vertex trees defeats reconstruction from local counts. | [Lean](results/subtree-polynomials/VERIFICATION.md) · [Checks](results/subtree-polynomials/verify.py) |
| [Four-cycles versus stars](results/cycle-star/README.md) | Proposed exact Ramsey numbers for infinitely many stars with three more leaves than an odd square (Erdős 552). | [Partial Lean](results/cycle-star/VERIFICATION.md) · [Checks](results/cycle-star/check.py) |

## Automata and sequences

| Note | Contribution | Evidence |
|---|---|---|
| [Transducer atoms](results/transducer-atoms/README.md) · [PDF](results/transducer-atoms/note.pdf) | A continuum of pairwise incomparable noncomputable atoms answers both parts of Open Problem 5 of Endrullis, Klop and Bakhshi. | [Lean](results/transducer-atoms/proof/Atoms/Noncomputable.lean) |
| [Asymmetry in separating words](results/word-separation/README.md) | For equal-length binary words, swapping which word an NFA must accept can cost exponentially many states. | [Lean](results/word-separation/VERIFICATION.md) |
| [Degrees of infinite streams](results/stream-extensions/README.md) | A transducer atom in every Turing degree, restricted minimal covers and a prime-set obstruction. | Written |
| [Polynomial transducer degrees](results/polynomial-streams/README.md) | Decision procedures for polynomial equivalence in every order and for comparison below a pure power. | Written · [Checks](results/polynomial-streams/compare.py) |
| [Shifted Hankel determinants](results/hankel-folding/README.md) | An extension of the regular seven-letter result to arbitrary folding instructions and a minimum in a restricted class. | Written · [Checks](results/hankel-folding/check.py) |

## Additive number theory

| Note | Contribution | Evidence |
|---|---|---|
| [Progression colorings](results/progression-coloring/README.md) | A proposed upper bound of $\exp(C(\log N)^{7/8}(\log\log N)^{5/8})$ colors for Erdős 160 and all fixed spans. A separate construction partitions cyclic groups into uniform sets free of four-term progressions. | [Partial Lean](results/progression-coloring/VERIFICATION.md) · [Checks](results/progression-coloring/check.py) |
| [Sums from an additive basis](results/additive-basis/README.md) | A proposed basis with at most $C\log n/(\log\log n)^2$ ordered representations of every sufficiently large integer. Erdős 28 remains open. | [Partial Lean](results/additive-basis/VERIFICATION.md) · [Checks](results/additive-basis/check.py) |
| [A range obstruction for representation functions](results/representation-range/README.md) | Three summands suffice for a counterexample to the proposed range extension after Táfula’s Theorem 1.4. | [Lean](results/representation-range/VERIFICATION.md) |
| [Prescribed representation profiles](results/representation-profiles/README.md) | Prescribed relative asymptotics for slowly varying $g$ with $\log n/\log_3 n=o(g(n))$ and $g(n)=O(\log n)$. Here $\log_3$ is the third iterated logarithm. | Written |
| [Cyclic sums and progression tests](results/cyclic-sum-counts/README.md) | A finite lemma for Erdős 66 combining nearly flat sum counts with simultaneous progression bounds. | Written |

## Arithmetic and Diophantine approximation

| Note | Contribution | Evidence |
|---|---|---|
| [Sums of adjacent products](results/sun-products/README.md) | Exact scores for every prescribed final entry. Sun’s unique power of two occurs for all sufficiently large orders and from 5 through 2^1000000. | [Partial Lean](results/sun-products/VERIFICATION.md) · [Checks](results/sun-products/check.py) |
| [Unitary perfect numbers](results/unitary-perfect/README.md) | A search through 10¹⁰⁰, an exclusion for two repeated squares, a sieve and a partial certificate at exponent 18 (Erdős 1052). | [Partial Lean](results/unitary-perfect/VERIFICATION.md) · [Searches](results/unitary-perfect/SIZE.md#verification) |
| [Weird numbers with two odd primes](results/weird-numbers/README.md) | A formal proof of a strengthened Iannucci bound, an enumeration through k = 23 and sieve estimates. | [Lean](results/weird-numbers/VERIFICATION.md) · [Counts](results/weird-numbers/counts.csv) |
| [Finite Pierce expansions](results/pierce-expansions/README.md) | A proposed uniform exponent of 19/65 plus epsilon, using per-pattern estimates from Davies. | [Partial Lean](results/pierce-expansions/VERIFICATION.md) |
| [A finite-prime tangent test](results/totient-tangents/README.md) | Alternative derivation of a previously stated criterion for the derivative of the totient-ratio distribution (Erdős 50). | Written |
| [Function-field Littlewood exceptional sets](results/littlewood/README.md) | Infinite logarithmic Hausdorff dimension for every odd finite field by descent from extensions. | [Lean](results/littlewood/VERIFICATION.md) |

## Analysis and quadrature

| Note | Contribution | Evidence |
|---|---|---|
| [Derivative sampling at Gauss nodes](results/gauss-sampling/README.md) | A sharp bound for polynomials with derivative samples at Gauss nodes and an inequality for two evaluation points. | [Lean](results/gauss-sampling/VERIFICATION.md) · [Checks](results/gauss-sampling/check_moments.py) |
| [Gauss–Legendre nodes and weights](results/legendre-bounds/README.md) | Proposed proofs of López Pouso–Segura Conjectures 1 and 6 and corrected sharp estimates. | Written · [Checks](results/legendre-bounds/check.py) |

## Checking a proof

The [verification guide](VERIFY.md) includes the original instructions for [node reliability](VERIFY.md#node-reliability) and [transducer degrees](VERIFY.md#transducer-degrees). The other Lean projects each include a replay script and a list of exported statements.

## Review and corrections

These are research notes. A formal proof checks the stated definitions and hypotheses. The literature comparisons do not establish priority or peer review. To report an error, please identify the note, version and exact statement in a [GitHub issue](https://github.com/vzhu08/math-results/issues).
