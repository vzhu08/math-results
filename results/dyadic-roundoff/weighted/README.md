# Verification of DyadicRoundoff.weighted_recursion

[Checked declaration](AstraLive/Solution.lean) · [Result and paper](../README.md)

The verified conditional theorem assumes positive weights, two scalar quadratic bounds, a signed scalar unit witness, and the base and recursion for the majorant. It establishes the Hilbert-space inequality, the upper bound at every depth, and exact attainability for the leaf-only recursion. The DPS coefficients, gate analysis and numerical exponent remain written.

The pinned Lean 4.36.0 Comparator and default kernel accepted this declaration with only propext, Classical.choice and Quot.sound. This standalone Lake package pins the Mathlib revision in [lakefile.toml](lakefile.toml).

    lake exe cache get
    lake build Check

The Lean files are provided under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex developed, reviewed and formalized the argument.
