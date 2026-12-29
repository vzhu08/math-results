# Lean verification of the five-cell calculation

[EulerMinmod.five_cells](AstraLive/Solution.lean) verifies the finite reduced arithmetic recursion, both-stage positivity and squared-speed guards, mass equality and strict increase of the real sum of negative density times log specific entropy parameter by more than 8 × 10⁻¹².

The identification with the HLL and CFL conventions and the implication for the periodic cell inequalities are in the written paper.

Run `lake build Check` and `lake env lean Check.lean` using the pinned Lean 4.36.0 and Mathlib revisions. [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the proof.
