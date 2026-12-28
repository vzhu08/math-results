# Three formula-level results for the Kohn spectrum

- [SpectralGeometry.kohnDivisorInversion](AstraLive/DivisorProof.lean) proves inversion from all positive divisor tests for the equal-order weighted model, including recovery on natural pairs with a zero coordinate. The finite test bound in the paper is written.
- [SpectralGeometry.kohnLensRigidity](AstraLive/LensProof.lean) proves rigidity of the congruence model for every order, including order one, from all positive indices. The paper supplies the cited geometric dictionary.
- [SpectralGeometry.kohnBidegreeRecovery](AstraLive/BidegreeProof.lean) proves the alternating-diagonal criterion and the exact-order obstruction for the stated formula model. The real-dimension-five geometric result is written.

Use Lean 4.36.0 and the pinned Mathlib revision. Run `lake build Check` and `lake env lean Check.lean` to inspect the declarations and their axioms. The package is [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proofs.
