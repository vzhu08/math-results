# Simultaneous Fourier zeros at fast scales

[AsymmetricFourier.fast_scales](AstraLive/Solution.lean) verifies Theorem 1 under the stated strict two-tail gap and scale hypotheses. It gives a countable complex linearly independent sequence of Schwartz functions with the two prescribed sets of zeros. The endpoint, the smaller H(S) space and the separate example verification remain outside this package.

Use Lean 4.36.0 and the pinned Mathlib revision in the manifest. Run lake build Check and lake env lean Check.lean to inspect the declaration and axiom report. The package is [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proof.
