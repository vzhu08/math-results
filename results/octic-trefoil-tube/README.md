# An octic tube around a trefoil

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#octic-trefoil-tube)

## Result

The paper constructs a degree-eight polynomial whose entire real zero set at the specified level is the smooth boundary of a tube around a trefoil, and obtains the matching degree minimum for that scope using Kuperberg’s geometric lower bound. See the [original question](https://arxiv.org/pdf/math/9712205v2#page=7).

## Scope and verification

The construction passed a private unconditional Lean check. The checked lower bound assumes the separated four-contact line for every competing tube. The paper invokes the published geometric result. The outside-knotted variant and singular cases are excluded.

Reproduction material is included: [phase.py](phase.py). Vincent Zhu directed the research. OpenAI Codex developed and checked the argument and prepared the manuscript. A separate Codex session assessed the mathematical argument.
