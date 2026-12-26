# Strict spectral gaps for the uniform spline Laplacian

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#strict-spectral-gaps-for-the-uniform-spline-laplacian) · [Verification](#verification)

## Result

For every spline degree $p\ge1$ and continuity $0\le k<p$, the ordered eigenvalue ranges of the generalized stiffness and mass symbol are strictly separated across every adjacent pair of branches. The maximum of each branch is strictly below the minimum of the next branch, even when the extrema occur at different phases. This establishes [Garoni et al.'s conjecture in Remark 2.3](https://www.2pi.se/publications/pdf/p10.pdf#page=23) for the generalized Laplacian symbol. The statement is vacuous for a single branch. Exceptional modes of finite boundary problems remain outside the claim.

## Verification

This is a written proof, including the reduction from the spline cell pencil. The [Python checker](check.py) verifies the quadratic example and gives exact sign certificates for 165 gaps across 45 degree and continuity pairs through degree ten. The exact Lean statement passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed the proof, implemented the checker and prepared the manuscript. A separate Codex session assessed the proof brief and statement.
