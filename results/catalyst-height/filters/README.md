# Conditional candidate-filter inequalities

[Lean source](AstraLive/Solution.lean) · [Paper](../paper.pdf)

CatalystHeight.candidate_filters proves seven real inequalities from the stated normalized cost bound and the ordering, height and cutoff hypotheses. The verified conclusions include the product and sum cutoffs, a quadratic bound around the middle value and a two-case alternative. The proof assumes the real hypotheses directly. It gives no coverage to the integer optimization, enumeration, runtime or second term.

[Check.lean](Check.lean) shows the exact declaration and its axioms using the pinned Lake environment. The Lean package is licensed under [Apache-2.0](LICENSE).
