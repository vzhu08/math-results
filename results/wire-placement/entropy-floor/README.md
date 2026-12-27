# Verification of WirePlacement.modular_error_floor

[Checked declaration](AstraLive/Solution.lean) · [Result and paper](../README.md)

Lean verifies a conditional finite entropy inequality. It assumes the amplified entropy premise, positive k and Q, nonnegative error and nonnegative adjusted gap. No arithmetic tensor reduction, rate or finite instance is verified by this declaration.

The pinned Lean 4.36.0 Comparator and default kernel accepted this declaration with only propext, Classical.choice and Quot.sound. This standalone Lake package pins the Mathlib revision in [lakefile.toml](lakefile.toml).

    lake exe cache get
    lake build Check

The Lean files are provided under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex developed, reviewed and formalized the argument.
