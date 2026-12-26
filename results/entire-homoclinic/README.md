# An entire homoclinic orbit at a hyperbolic equilibrium

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#an-entire-homoclinic-orbit-at-a-hyperbolic-equilibrium) · [Verification](#verification)

## Result

The paper gives a written construction addressing [Fiedler's existence question](https://arxiv.org/pdf/2310.08136v2#page=11). An autonomous entire vector field on complex 44-space is real on the real locus and has a hyperbolic equilibrium at zero. It has a nonconstant entire trajectory, real for real time, that tends to zero in both real-time directions.

The example is specified by limits and exact comparisons. The construction supplies no effective convergence rate for those limits. Other trajectories need not extend to all complex times.

## Verification

A separate Codex session independently assessed the written existence argument. The [Levi-form check](levi.py) and [rational estimates](estimates.py) reproduce local identities and constants used in the paper. The exact existence statement passed Lean elaboration. Vincent Zhu directed the research. OpenAI Codex developed and assessed the proof, prepared the manuscript and wrote the checks.
