# Sharpness at positive finite surjection rates

[AstraLive.sharpRegularity](AstraLive/Solution.lean) proves the result for a locally closed graph in arbitrary real Banach spaces. One Lipschitz direction realizes every loss from zero to the full positive finite surjection rate, including the endpoint. The statement uses strict local lifting. The paper supplies the zero-rate case, the radius corollary and the local line property.

Run `lake build Check` and `lake env lean Check.lean` using the pinned Lean 4.36.0 and Mathlib revisions. The declaration uses `propext`, `Classical.choice` and `Quot.sound`. [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the proof.
