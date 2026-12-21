# Mathematical results catalog

Research directed by **Vincent Zhu**. These AI-assisted notes give the precise claim, the argument or computation, and the limits of the evidence.

**[Search the catalog](https://vzhu08.github.io/math-results/)** · [External checks, citations and subsequent use](https://vzhu08.github.io/math-results/record/) · [Download BibTeX](https://vzhu08.github.io/math-results/citations.bib)

[Results by subject](results/README.md) · [Companion results](COMPANIONS.md) · [Conjectures and open questions](conjectures/README.md) · [Observations](observations/README.md) · [Verification guide](VERIFY.md)

## Featured results

### Solved problems and counterexamples

| Problem | Result | Lean verification and evidence | Prior work |
|---|---|---|---|
| [Kauers–Zeilberger Conjecture 1a](results/young-runs/README.md) | The count of standard three-row tableaux with every maximal run of length at least two is not P-recursive. | [Complete Lean](results/young-runs/1a/Check.lean) · [Replay guide](results/young-runs/VERIFICATION.md) · [Paper](results/young-runs/KZ-1a-1b.pdf) · [LaTeX](results/young-runs/KZ-1a-1b.tex) | [Comparison](PRIOR-WORK.md#restricted-tableau-runs) |
| [Kauers–Zeilberger Conjecture 1b](results/young-runs/README.md) | The count of standard three-row tableaux with every maximal run of odd length is not P-recursive. | [Complete Lean](results/young-runs/1b/Check.lean) · [Replay guide](results/young-runs/VERIFICATION.md) · [Paper](results/young-runs/KZ-1a-1b.pdf) | [Comparison](PRIOR-WORK.md#restricted-tableau-runs) |
| [Endrullis–Klop–Bakhshi Open Problem 5](results/transducer-atoms/README.md) | There are continuum many pairwise incomparable noncomputable atoms in the finite-state transducer degrees. | [Complete Lean](results/transducer-atoms/README.md#verification) · [Two-page paper](results/transducer-atoms/note.pdf) | [Screened](PRIOR-WORK.md#transducer-atoms) |
| [Brown–Mol inflection conjecture](results/subtree-polynomials/INFLECTIONS.md) | A 33-vertex tree has three interior inflection points in its node reliability curve, refuting the conjecture that every tree of order at least four has exactly one. | [Complete Lean](results/subtree-polynomials/VERIFICATION.md#inflection-points) · [Exact checks](results/subtree-polynomials/INFLECTIONS.md#reproducing-the-tables) | [Screened](PRIOR-WORK.md#node-reliability) |
| [Bartha–Burcsi subtree reconstruction question](results/subtree-polynomials/reconstruction.md) | Two nonisomorphic 30-vertex trees share their global subtree counts and all local count vectors under one vertex bijection. | [Complete Lean](results/subtree-polynomials/VERIFICATION.md#crossings-and-reconstruction) · [Exact checks](results/subtree-polynomials/verify.py) | [Comparison](results/subtree-polynomials/prior-work.md) |
| [Nevai’s quartic Freud uniqueness question](results/nevai/README.md) | At starting boundary $1$ and parameter $-150$, positive infinite solutions exist with the first entry after the boundary in each of three disjoint intervals. | [Complete Lean](results/nevai/CHECKS.md#lean-replay) | [Comparison](PRIOR-WORK.md#the-quartic-freud-recurrence) |
| [Iannucci’s conjecture (6) on weird numbers](results/weird-numbers/README.md) | The conjectured upper bound on divisor-sum excess for weird numbers of the form $2^kpq$ is proved with a stronger bound, using an inequality implicit in Yi Yu’s work. | [Complete Lean](results/weird-numbers/VERIFICATION.md) | [Screened](PRIOR-WORK.md#weird-numbers) |
| [Táfula’s proposed range extension](results/representation-range/README.md) | A three-summand counterexample refutes the proposed extension following Theorem 1.4. | [Complete Lean](results/representation-range/VERIFICATION.md) | [Screened](PRIOR-WORK.md#representation-ranges) |
| [Ternary case of the May 2010 period question](results/ternary-periods/README.md) | The maximum cycle length of an $n$-coordinate ternary formula map allowing constants is $2^n$. | [Complete Lean](results/ternary-periods/README.md#verification) | [Screened](PRIOR-WORK.md#ternary-periods) |
| [Kimberling’s Problem 23](results/kimberling-23/README.md) | A binary criterion characterizes exactly which real slopes have floor subsequences satisfying a constant-coefficient linear recurrence. | [Complete Lean](results/kimberling-23/lean/Check.lean) · [Replay guide](VERIFY.md#december-15-proof-projects) | [Earlier solution credited](PRIOR-WORK.md#special-numbers) |
| [Eulerian orientations](results/eulerian-orientations/CONJECTURE-A.md) | For regular pseudographs of each fixed even degree d ≥ 4, the uniform lower bound improves the coefficient in Conjecture A of Srimani, Verstraëte and Yang by a factor of √(d/2). | [Lean uniform bound](results/eulerian-orientations/uniform/README.md) · [Lean packing bound](results/eulerian-orientations/packing/README.md) · [Paper](results/eulerian-orientations/paper.pdf) · [LaTeX](results/eulerian-orientations/paper.tex) | [Believed novel](PRIOR-WORK.md#eulerian-orientations) |

### Further theorems

| Topic | Result | Lean verification and evidence | Prior work |
|---|---|---|---|
| [Independent-set counts in caterpillars and trees](results/independent-set-counts/README.md) | The set of counts realized by caterpillars has density zero. Across all trees, the count set has lower growth exponent at least $13/20$. Whether it has positive lower density remains open. | [Complete Lean](results/independent-set-counts/VERIFICATION.md) | [Screened](PRIOR-WORK.md#independent-sets) |
| [Reversing nondeterministic word separation](results/word-separation/README.md) | On equal-length binary words, a $q$-state separator in one direction can require at least $2^{(q-4)/2}$ states in reverse, for every $q\ge4$. | [Complete Lean](results/word-separation/VERIFICATION.md) | [Earlier exponential bound](PRIOR-WORK.md#separating-words) |
| [Prescribed intersections of tree reliability curves](results/subtree-polynomials/crossings.md) | Every finite set of rational points in $(0,1)$ is the exact interior intersection set of the node reliability curves of two trees of maximum degree at most four. | [Complete Lean](results/subtree-polynomials/VERIFICATION.md#crossings-and-reconstruction) | [Screened](PRIOR-WORK.md#subtree-polynomials) |
| [Function-field Littlewood exceptional sets](results/littlewood/README.md) | The exceptional set has infinite logarithmic Hausdorff dimension over every odd finite field. | [Complete Lean](results/littlewood/VERIFICATION.md) | [Screened](PRIOR-WORK.md#function-field-littlewood) |
| [Derivative sampling at Gauss nodes](results/gauss-sampling/README.md) | For degree at most $N$, a polynomial vanishing at $-1$ with derivative samples bounded by one at the $N$ nodes has magnitude at most $1+T$ on $[-1,T]$, where $T$ is the largest node. The bound is sharp. | [Lean with external premises](results/gauss-sampling/VERIFICATION.md) · [Quadrature assumptions](results/gauss-sampling/README.md#the-question) | [Screened](PRIOR-WORK.md#derivative-sampling) |
| [Parity of solid tableau counts](results/solid-tableaux/README.md) | For shape $(3,1)$ times a chain of length $n$, the count is odd exactly when $3(n+1)$ has two ones in binary. Nonholonomicity remains open. | No Lean · [Written proof and finite checks](results/solid-tableaux/README.md) | [Screened](PRIOR-WORK.md#solid-tableau-parity) |

### Proposed solutions and restricted results

| Problem | Result and scope | Lean verification and evidence | Prior work |
|---|---|---|---|
| [Optimal part counts in random completion](results/clique-phases/README.md) | Proposed proof of Conjecture 6.2 of Zhao, Wang and Zhou. At every switch exactly two consecutive choices tie. The same phases occur for sufficiently large finite hosts. | [Written proof](results/clique-phases/paper.pdf) · [Two Lean lemmas](results/clique-phases/AstraLive/Solution.lean) | [Believed novel](PRIOR-WORK.md#consecutive-clique-phases) |
| [Poisson limits of sparse polynomials](results/rare-patterns/README.md) | Two passes detect Poisson convergence for rare products with bounded support size, even with divergent original means. The same rule handles local subgroup constraints under a projection bound. | [Written proof](results/rare-patterns/paper.pdf) · [Lean tail estimate](results/rare-patterns/AstraLive/Solution.lean) · [Lean bounded-mean criterion](results/rare-patterns/truncation/README.md) | [Believed novel](PRIOR-WORK.md#poisson-limits-of-sparse-polynomials) |
| [Poisson limits for monochromatic hyperedges](results/monochromatic-poisson/README.md) | At bounded rank and mean, the probability of a proper coloring determines full Poisson approximation at matching means. A two-pass test also covers loss of mean. | [Written proof](results/monochromatic-poisson/paper.pdf) · [Lean upper bound](results/monochromatic-poisson/labelled/README.md) · [Two Lean lemmas](results/monochromatic-poisson/AstraLive/Solution.lean) | [Believed novel](PRIOR-WORK.md#poisson-limits-for-monochromatic-hyperedges) |
| [Quartic Freud boundary classification](results/nevai/README.md) | A proposed proof gives uniqueness for every real parameter exactly at nonpositive starting boundaries. | [Partial Lean](results/nevai/CHECKS.md#lean-replay) · [Exact checks](results/nevai/CHECKS.md) | [Believed novel](PRIOR-WORK.md#the-quartic-freud-recurrence) |
| [Soifer’s six class](results/soifer/README.md) | A proposed three-chord criterion tests whether a convex figure admits five points for which every triangle has area greater than one quarter of the figure’s area. | [Partial Lean](results/soifer/CHECKS.md#formal-scope) · [Exact checks](results/soifer/CHECKS.md) | [Screened](PRIOR-WORK.md#soifers-six-class) |
| [Sparse random graph alignment](results/graph-alignment/README.md) | A proposed deterministic $O(n^2\log n)$ algorithm attains asymptotically optimal overlap with high probability for independent $G(n,p)$ graphs when $np$ diverges and $np^2=o(\log n)$. | [Partial Lean](results/graph-alignment/CHECKS.md#lean) · [Finite tests](results/graph-alignment/CHECKS.md#program) | [Believed novel](PRIOR-WORK.md#sparse-graph-alignment) |
| [Boyer’s sum-product squares](results/sum-product-cycles/README.md) | An exact exclusion for order-six squares in the balanced six-pair family. Boyer’s general question remains open. | No Lean · [Exact computation and reduction](VERIFY.md#balanced-six-cycles) | [Screened](PRIOR-WORK.md#balanced-cycles) |

<a name="browse-the-collection"></a>

## Browse by subject

<a name="graph-theory"></a><a name="probability"></a><a name="automata-and-sequences"></a><a name="additive-number-theory"></a><a name="arithmetic-and-diophantine-approximation"></a><a name="analysis-and-quadrature"></a>

[Graph theory](results/README.md#graph-theory) · [Probability](results/README.md#probability) · [Automata and sequences](results/README.md#automata-and-sequences) · [Additive number theory](results/README.md#additive-number-theory) · [Arithmetic and Diophantine approximation](results/README.md#arithmetic-and-diophantine-approximation) · [Analysis and quadrature](results/README.md#analysis-and-quadrature) · [Convex geometry](results/README.md#convex-geometry)

<a name="checking-a-proof"></a>

## Evidence and citation

Each result and document has a **Cite** section on the [website](https://vzhu08.github.io/math-results/). Its BibTeX points to the exact Git revision in that snapshot. For the whole collection, use [CITATION.cff](CITATION.cff). The [immutable releases](https://github.com/vzhu08/math-results/releases) preserve published snapshots. Their dates record when the archive was made.

Each verification label applies to the claim in its row. See the [verification guide](VERIFY.md) for theorem names, pinned toolchains and replay instructions.

- **Complete Lean** means Lean checks the stated result.
- **Lean with external premises** means Lean checks the implication from facts justified separately.
- **Partial Lean** means Lean checks lemmas or special cases. The linked notes identify the steps supplied by a written argument or computation.
- **No Lean** means the evidence listed is a written argument, a computation, or both. Exact checks and finite tests are linked where available under any status.

The [prior-work index](PRIOR-WORK.md) records dated comparisons and the [claims we believe are new](PRIOR-WORK.md#claims-we-believe-are-new). **Screened** means we reviewed prior work and reserve judgment on novelty. The [version history](VERSIONS.md) provides permanent citation links.

## Review and corrections

The [external record](https://vzhu08.github.io/math-results/record/) distinguishes citations, applications, independent confirmations, corrections and external Lean runs. A receipt covers only the named declarations at the checked commit. Use **Report evidence** on a result page to suggest an entry with a public source and the precise scope of the check or use. Reports are public and reviewed before inclusion.

These are research notes. A formal proof checks the stated definitions and hypotheses. The literature comparisons do not establish priority or peer review. To report an error, please identify the note, version and exact statement in a [GitHub issue](https://github.com/vzhu08/math-results/issues).
