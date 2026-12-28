# Atomicity and uniqueness for two-ended heat controls

[HeatBoundary.every_minimizer_atomic](AstraLive/Atomic.lean) proves existence at the positive infimum, common supports for all attaining pairs, atomicity and the separate terminal mass laws. [HeatBoundary.unique_minimizer](AstraLive/Unique.lean) proves uniqueness of the ordered pair and equality of the endpoint measures for reflection-symmetric data.

The two declarations implement the endpoint-inclusive sine-moment terminal trace stated in the paper, for a real $L^2$ initial class distinct from the constant target and without a state constraint. Use Lean 4.36.0 and the pinned Mathlib revision. Run `lake build Check` and `lake env lean Check.lean` to inspect both declarations and their axioms. The package is [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proofs.
