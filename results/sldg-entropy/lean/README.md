# Lean verification of entropy loss under projected translation

Vincent Zhu directed the research. OpenAI Codex prepared and checked the formal proofs.

Run `lake build Check` with Lean 4.36.0 and the pinned Lake dependencies. The module AstraLive.Solution exposes:

- [SLDGEntropy.affine_loss](AstraLive/Affine.lean). Exact integrated entropy decreases by more than 0.03 for the positive degree-one example. The tight rational enclosure in the article has a separate arithmetic check.
- [SLDGEntropy.every_positive_degree](AstraLive/AllDegrees.lean). For each positive degree, fixed positive affine inputs and a positive shift threshold give strict entropy loss for every shift below the threshold, with positive outputs and the stated moments.

These first two declarations concern the projected one-dimensional translation. Proposition 3 and Theorem 1 in the [article](../paper.pdf) describe their scopes.

## Full nodal Strang cycle

[SLDGEntropy.strang_loss](AstraLive/Strang.lean) checks Theorem 4 for the periodic two-by-two bilinear tensor nodal Gauss scheme. The initial state is neutral. All stages stay positive and the exact integrated entropy decreases by more than t/20000 for sufficiently small positive t. The threshold can depend on the fixed real matrix that maps drifted charge to the electric field. The theorem concerns the specified orientations and both line moments.
