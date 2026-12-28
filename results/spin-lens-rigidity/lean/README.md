# Signed Dirac generating functions for spin lens spaces

[SpectralGeometry.spinLensRigidity](AstraLive/Solution.lean) verifies the analytic and arithmetic implication in the generating-function model. At every order and for either orientation sign, equality of the signed generating functions gives the corresponding equality or inversion congruence modulo twice the order. The identification of the functions with geometric Dirac spectra and of the congruences with spin isometries uses the published formulas and classification cited in the paper.

Use Lean 4.36.0 and the pinned Mathlib revision. Run `lake build Check` and `lake env lean Check.lean` to inspect the declaration and axioms. The package is [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proof.
