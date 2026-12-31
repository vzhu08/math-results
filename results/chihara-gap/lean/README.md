# Conditional gap estimate

[Chihara.recurrence_gap](AstraLive/Solution.lean) verifies the gap at a specified degree under the block bounds and coefficient identities in the statement. The construction of the recurrence, its asymptotic coefficient ratio and escape of its extreme zeros are proved in the paper.

Run `lake build Check` and `lake env lean Check.lean` using the pinned Lean 4.36.0 and Mathlib revisions. The declaration uses `propext`, `Classical.choice` and `Quot.sound`. [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the proof.
