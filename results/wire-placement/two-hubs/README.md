# Verification of WirePlacement.strict_two_hubs

[Checked declaration](AstraLive/Solution.lean) · [Result and paper](../README.md)

Lean verifies the exact criterion for strict savings with two hubs per branch in a nontrivial finite-dimensional real inner product space. It covers arbitrary terminal sites, positive matching weights, all spokes, and nonnegative hub-edge capacities. The general graph, planar optimal gaps, and arithmetic conclusions are written.

The pinned Lean 4.36.0 Comparator and default kernel accepted this declaration with only propext, Classical.choice and Quot.sound. This standalone Lake package pins the Mathlib revision in [lakefile.toml](lakefile.toml).

    lake exe cache get
    lake build Check

The Lean files are provided under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex developed, reviewed and formalized the argument.
