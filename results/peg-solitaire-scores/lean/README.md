# Lean verification of greedy central play

[SmartGame.greedy_center](AstraLive/Solution.lean) checks the 33-hole English board with the center initially vacant. The fixed linear integer score uniquely maximizes each of 31 legal jumps and the last position is a terminal singleton at the center. The [paper](../paper.pdf) describes the original question and the scope of the Maple interpretation. The symmetry-constrained result is outside this Lean package.

Run `lake build` from this directory with the pinned Lean 4.36.0 and Mathlib versions. [Check.lean](Check.lean) shows the exact declaration and prints its axioms. The independent pinned Comparator checked the same proof against the frozen statement. The standalone proof uses only `propext`. The proof package is licensed under [Apache-2.0](LICENSE).
