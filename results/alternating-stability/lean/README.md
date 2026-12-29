# Lean verification of a stable pair without global regularity

The exact declaration [AlternatingProjectionGap.interior_counterexample](AstraLive/Solution.lean) checks the real three-dimensional cone and halfspace. For every positive tolerance there is a halfspace point within that distance of the cone and at least one half from every common point. For any admissible approximating sets, both projection subsequences converge in norm to a common point. The initialization is arbitrary.

The written paper gives the stronger explicit separation along its integer-index sequence. It also proves the general fair-order characterization and compares the cone example to the published statement.

Run `lake build Check` and `lake env lean Check.lean` using the pinned Lean 4.36.0 and Mathlib revisions. The standalone replay matched the exact checked declaration and reported only `propext`, `Classical.choice`, and `Quot.sound`. [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the proof.
