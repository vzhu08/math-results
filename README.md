# Mathematical results

Research directed by **Vincent Zhu**. These AI-assisted research notes include proofs, counterexamples, partial results and computational evidence. Each note identifies the question, the contribution and its limits.

[Graph theory](#graph-theory) · [Automata and sequences](#automata-and-sequences) · [Additive number theory](#additive-number-theory) · [Arithmetic and Diophantine approximation](#arithmetic-and-diophantine-approximation) · [Analysis and quadrature](#analysis-and-quadrature)

**Lean** links to formal statements checked by the Lean kernel. **Partial Lean** covers specific lemmas of a longer argument. **Written** marks a proposed proof without formal verification. **Checks** links to reproducible calculations. Supplements may have different evidence from the main theorem.

[Verification guide](VERIFY.md) · [Version history and citation](VERSIONS.md)

## Graph theory

| Note | Contribution | Evidence |
|---|---|---|
| [Node reliability](results/node-reliability/README.md) · [PDF](results/node-reliability/note.pdf) | A 33-vertex tree has three inflection points. This holds for every larger singly subdivided star. | [Lean](NodeReliability.lean) |
| [Independent sets in caterpillars and trees](results/independent-set-counts/README.md) | The caterpillar counts have natural density zero. For all finite trees the lower growth exponent is at least 13/20. | [Lean](results/independent-set-counts/VERIFICATION.md) · [Checks](results/independent-set-counts/check.py) |

## Automata and sequences

| Note | Contribution | Evidence |
|---|---|---|
| [Transducer atoms](results/transducer-atoms/README.md) · [PDF](results/transducer-atoms/note.pdf) | A continuum of pairwise incomparable noncomputable atoms answers both parts of Open Problem 5 of Endrullis, Klop and Bakhshi. | [Lean](results/transducer-atoms/proof/Atoms/Noncomputable.lean) |
| [Degrees of infinite streams](results/stream-extensions/README.md) | An effective family of atoms, restricted minimal covers and a prime-set obstruction. | Written |
| [Shifted Hankel determinants](results/hankel-folding/README.md) | A seven-letter construction for arbitrary folding instructions and a minimum in a restricted class. | Written · [Checks](results/hankel-folding/check.py) |

## Additive number theory

| Note | Contribution | Evidence |
|---|---|---|
| [Prescribed representation profiles](results/representation-profiles/README.md) | Relative asymptotics for slowly varying counts strictly above log n divided by the third iterated logarithm, up to logarithmic order. | Written |
| [Cyclic sums and progression tests](results/cyclic-sum-counts/README.md) | A finite construction combining nearly flat sum counts with simultaneous upper bounds for progressions. | Written |

## Arithmetic and Diophantine approximation

| Note | Contribution | Evidence |
|---|---|---|
| [A finite-prime tangent test](results/totient-tangents/README.md) | A proposed converse to a finite-prime test for the distribution of the totient ratio. | Written |

## Analysis and quadrature

| Note | Contribution | Evidence |
|---|---|---|
| [Gauss–Legendre nodes and weights](results/legendre-bounds/README.md) | Proposed proofs of López Pouso–Segura Conjectures 1 and 6 and corrected sharp estimates. | Written · [Checks](results/legendre-bounds/check.py) |

## Review and corrections

These are research notes. A formal proof checks the stated definitions and hypotheses. The literature comparisons do not establish priority or peer review. To report an error, please identify the note, version and exact statement in a [GitHub issue](https://github.com/vzhu08/math-results/issues).
