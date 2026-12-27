# Verification of DyadicRoundoff.sharp_recursion

[Exact declaration](AstraLive/Solution.lean) · [Paper and result](../README.md)

The proof assumes g >= 1, the one-step bound, a scalar equality witness and the base case and recurrence for T. It proves the finite upper estimate and attainment for the leaf-only model. The one-level DPS estimate and the numerical rate remain written.

The pinned independent Comparator and default kernel accepted the named declaration. Its transitive axioms are propext, Classical.choice and Quot.sound.

Run the standalone check from this directory.

    lake exe cache get
    lake build Check

The project pins Lean 4.36.0 and [Mathlib](lakefile.toml).
Its Lean source is available under [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and verified the formal proof.
