# Lean verification of the weighted cut inequality

[Erdos25PrimeCut.weighted_cut](AstraLive/Solution.lean) is a finite Cauchy–Schwarz inequality. Each index is assigned a compatible residue label, and each label has a selected divisor. The statement assumes nonnegative weights and explicit per-label and per-cut budgets. It bounds the square of the total weight in terms of the stated budgets. The proof allows empty sets and zero weights.

The arithmetic estimates needed to establish the budgets and the limiting density question in [Erdős 25](https://www.erdosproblems.com/25) remain open in the formalization.

Run the pinned package with Lake. [Check.lean](Check.lean) shows the exact declaration and its axioms. The Lean package is licensed under [Apache-2.0](LICENSE).
