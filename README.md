# Mathematical results catalog

Research directed by **Vincent Zhu**. These AI-assisted notes give the precise claim, the argument or computation, and the limits of the evidence.

[Results by subject](results/README.md) · [Companion results](COMPANIONS.md) · [Conjectures and open questions](conjectures/README.md) · [Observations](observations/README.md)

[Two non-P-recursive counts of standard Young tableaux with restricted runs](results/young-runs/KZ-1a-1b.pdf) · [LaTeX source](results/young-runs/KZ-1a-1b.tex) · [Lean proofs of Kauers and Zeilberger 1a and 1b](results/young-runs/VERIFICATION.md) · [Other December 15 studies](VERIFY.md#december-15-studies)

## Featured results

| Research question | Finding | Evidence | Novelty |
|---|---|---|---|
| [How many transducer atoms are there?](results/transducer-atoms/README.md) | There are continuum many pairwise incomparable noncomputable atoms. One construction answers both parts of Endrullis, Klop and Bakhshi’s Open Problem 5. | [Lean](results/transducer-atoms/proof/Atoms/Noncomputable.lean) · [Two-page paper](results/transducer-atoms/note.pdf) | [Screened](PRIOR-WORK.md#transducer-atoms) |
| [Can sparse random graphs be matched efficiently?](results/graph-alignment/README.md) | A proposed deterministic $O(n^2 \log n)$ algorithm achieves asymptotically optimal overlap with high probability for independent $G(n,p)$ graphs when $np$ diverges and $np^2=o(\log n)$. | **Proposed proof** · [Lean lemma and tests](results/graph-alignment/CHECKS.md) | [Believed novel](PRIOR-WORK.md#sparse-graph-alignment) |
| [Which independent-set counts occur in trees?](results/independent-set-counts/README.md) | Caterpillar counts have density zero. For all trees, the [lower growth exponent](results/independent-set-counts/LOWER.md) is at least 13/20. Positive lower density for all trees remains unresolved here. | [Lean](results/independent-set-counts/VERIFICATION.md) | [Screened](PRIOR-WORK.md#independent-sets) |
| [How expensive is reversing the acceptance requirement?](results/word-separation/README.md) | For equal-length binary words, the exponential lower bound improves from an exponent of $q/8-O(1)$ in [Borisov](https://github.com/numaro-tech/nsep-word-separation/blob/5470f1d029ea1d76501f06275f6de7b55ac8552c/paper/main.tex#L353-L370) to $(q-4)/2$ for a forward budget of $q$ states. | [Lean](results/word-separation/VERIFICATION.md) | [Known in part](PRIOR-WORK.md#separating-words) |
| [Can a larger range of representation counts always be prescribed?](results/representation-range/README.md) | A counterexample with three summands rules out the proposed extension of Táfula’s Theorem 1.4. The original theorem stands. | [Lean](results/representation-range/VERIFICATION.md) | [Screened](PRIOR-WORK.md#representation-ranges) |

<a name="browse-the-collection"></a>

## Browse by subject

<a name="graph-theory"></a><a name="probability"></a><a name="automata-and-sequences"></a><a name="additive-number-theory"></a><a name="arithmetic-and-diophantine-approximation"></a><a name="analysis-and-quadrature"></a>

[Graph theory](results/README.md#graph-theory) · [Probability](results/README.md#probability) · [Automata and sequences](results/README.md#automata-and-sequences) · [Additive number theory](results/README.md#additive-number-theory) · [Arithmetic and Diophantine approximation](results/README.md#arithmetic-and-diophantine-approximation) · [Analysis and quadrature](results/README.md#analysis-and-quadrature) · [Convex geometry](results/README.md#convex-geometry)

<a name="checking-a-proof"></a>

## Evidence and citation

The [verification guide](VERIFY.md) gives replay instructions. **Lean** applies to the linked formal statements. **Partial Lean** covers selected steps. **Written** indicates a proposed proof. **Checks** links to reproducible calculations. Each label applies only to its stated scope.

The [prior-work index](PRIOR-WORK.md) records dated comparisons and the [claims we believe are new](PRIOR-WORK.md#claims-we-believe-are-new). **Screened** means we reviewed prior work and reserve judgment on novelty. The [version history](VERSIONS.md) provides permanent citation links.

## Review and corrections

These are research notes. A formal proof checks the stated definitions and hypotheses. The literature comparisons do not establish priority or peer review. To report an error, please identify the note, version and exact statement in a [GitHub issue](https://github.com/vzhu08/math-results/issues).
