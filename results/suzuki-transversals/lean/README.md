# Verification of SuzukiTransversal.three_ut

[Checked declaration](AstraLive/Solution.lean) · [Result and paper](../README.md)

Lean proves unordered transversality for the explicit action in characteristic two at sizes 2^(2m+1), m positive. The family contains the translations, nonzero dilations, inversion and identity, and is closed under composition. The proof covers every distinct triple and surjective three-coloring. Identification with the standard Suzuki group and the prescribed-point strengthening are given in the written paper.

The pinned Lean 4.36.0 Comparator and default kernel accepted this declaration with only propext, Classical.choice and Quot.sound. This standalone Lake package pins the Mathlib revision in [lakefile.toml](lakefile.toml).

    lake exe cache get
    lake build Check

The Lean files are provided under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex developed, reviewed and formalized the argument.
