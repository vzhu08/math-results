# Verification of RwgMst.conditional_mean

[Exact declaration](AstraLive/Solution.lean) · [Paper and result](../README.md)

Positive n and K, 0 <= p <= 1 and either n = 1 or p > 0. The checked result gives positivity and the conditional mean. The joint threshold law and arithmetic cost bound remain written.

The pinned independent Comparator and default kernel accepted the named declaration. Its transitive axioms are propext, Classical.choice and Quot.sound.

Run the standalone check from this directory.

    lake exe cache get
    lake build Check

The project pins Lean 4.36.0 and [Mathlib](lakefile.toml).
Its Lean source is available under [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and verified the formal proof.
