# Common support and nonuniqueness of minimum-time controls

[NonnegativeControl.common_support_bound](AstraLive/SupportProof.lean) proves the common finite support bound for a real cyclic system with one nonnegative input, at every measure-feasible positive time minimizing either clock. The bound is `2 |D| ≤ n + 1 + Ω T / π`. The sharp fixed-system coefficient and attaining examples for that coefficient have written proof status.

[NonnegativeControl.steady_nonuniqueness](AstraLive/SteadyProof.lean) proves the stated fixed-system nonuniqueness family, with both optimal time infima, nonattainment by bounded densities, positive weights and the optimizer dimension. The dimension-three two-singleton example is included.

Use Lean 4.36.0 and the pinned Mathlib revision. Run `lake build Check` and `lake env lean Check.lean` in this package. [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proofs.
