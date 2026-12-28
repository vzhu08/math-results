# Minimum-time impulses in nonnegative scalar control

[NonnegativeControl.impulse_bounds](AstraLive/ImpulseBoundsProof.lean) proves both common-support bounds for a real cyclic system with one nonnegative input, at every positive measure-feasible time minimizing either clock. It verifies the definition of the fixed-system coefficient $W$, including the periodic case, and the sharp construction for every positive time when $W>0$. In that construction both infima equal the stated time, there is a measure using all $\lfloor WT/(2\pi)\rfloor+1$ sites, and the span of admissible weight differences has the stated dimension bound.

[NonnegativeControl.common_support_bound](AstraLive/SupportProof.lean) is the earlier standalone proof of the general bound.

[NonnegativeControl.steady_nonuniqueness](AstraLive/SteadyProof.lean) proves the stated fixed-system nonuniqueness family, with both optimal time infima, nonattainment by bounded densities, positive weights and the optimizer dimension. The dimension-three two-singleton example is included.

Use Lean 4.36.0 and the pinned Mathlib revision. Run `lake build Check` and `lake env lean Check.lean` in this package. [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proofs.
