# Mathematical results

Research directed by **Vincent Zhu**. These AI-assisted notes give the precise claim, the argument or computation, and the limits of the evidence.

[All results by subject](results/README.md) · [Conjectures and open questions](conjectures/README.md) · [Observations](observations/README.md) · [Novelty and prior work](PRIOR-WORK.md) · [Versions and citation](VERSIONS.md)

## Featured results

We believe [six specific claims](PRIOR-WORK.md#claims-we-believe-are-new) are new, including the sparse graph algorithm and the eventual tree embedding bound. **Screened** means we reviewed prior work and reserve judgment on novelty. The evidence column describes proof status separately.

| Research question | Finding | Evidence | Novelty |
|---|---|---|---|
| [How many transducer atoms are there?](results/transducer-atoms/README.md) | There are continuum many pairwise incomparable noncomputable atoms. One construction answers both parts of Endrullis, Klop and Bakhshi’s Open Problem 5. | [Lean](results/transducer-atoms/proof/Atoms/Noncomputable.lean) · [Two-page paper](results/transducer-atoms/note.pdf) | [Screened](PRIOR-WORK.md#transducer-atoms) |
| [Can sparse random graphs be matched efficiently?](results/graph-alignment/README.md) | A proposed deterministic $O(n^2 \log n)$ algorithm achieves asymptotically optimal overlap with high probability for independent $G(n,p)$ graphs when $np$ diverges and $np^2=o(\log n)$. | **Proposed proof** · [Lean lemma and tests](results/graph-alignment/CHECKS.md) | [Believed novel](PRIOR-WORK.md#sparse-graph-alignment) |
| [Which independent-set counts occur in trees?](results/independent-set-counts/README.md) | Caterpillar counts have density zero. For all trees, the [lower growth exponent](results/independent-set-counts/LOWER.md) is at least 13/20. Positive lower density for all trees remains unresolved here. | [Lean](results/independent-set-counts/VERIFICATION.md) | [Screened](PRIOR-WORK.md#independent-sets) |
| [Does swapping two words change the number of states needed to separate them?](results/word-separation/README.md) | Even for equal-length binary words, swapping which one a nondeterministic automaton must accept can increase the required number of states exponentially. | [Lean](results/word-separation/VERIFICATION.md) | [Screened](PRIOR-WORK.md#separating-words) |
| [Can a larger range of representation counts always be prescribed?](results/representation-range/README.md) | A counterexample with three summands rules out the proposed extension of Táfula’s Theorem 1.4. The original theorem stands. | [Lean](results/representation-range/VERIFICATION.md) | [Screened](PRIOR-WORK.md#representation-ranges) |

## Browse the collection

- **[Results](results/README.md)** includes theorems, counterexamples, stronger bounds, alternative arguments and restricted results. The [companion index](COMPANIONS.md) links individual extensions.
- **[Conjectures and open questions](conjectures/README.md)** identifies who posed each question and what remains unsettled by the linked work.
- **[Observations](observations/README.md)** pairs computations and partial findings with their reproducible evidence and limits.

<a name="graph-theory"></a><a name="automata-and-sequences"></a><a name="additive-number-theory"></a><a name="arithmetic-and-diophantine-approximation"></a><a name="analysis-and-quadrature"></a>

[Graph theory](results/README.md#graph-theory) · [Automata and sequences](results/README.md#automata-and-sequences) · [Additive number theory](results/README.md#additive-number-theory) · [Arithmetic and Diophantine approximation](results/README.md#arithmetic-and-diophantine-approximation) · [Analysis and quadrature](results/README.md#analysis-and-quadrature)

## Checking a proof

The [verification guide](VERIFY.md) gives replay instructions. **Lean** applies to the linked formal statements. **Partial Lean** covers selected steps. **Written** indicates a proposed proof. **Checks** links to reproducible calculations. Each label applies only to its stated scope.

## Review and corrections

These are research notes. A formal proof checks the stated definitions and hypotheses. The literature comparisons do not establish priority or peer review. To report an error, please identify the note, version and exact statement in a [GitHub issue](https://github.com/vzhu08/math-results/issues).
