# Strict bounds for the Stanley partition difference

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#stanley-partition-bounds)

## Result

The paper proves both strict inequalities posed by Berkovich and Garvan, for the absolute Stanley partition difference over the required even and odd ranges. The argument uses their dissection, exact initial comparisons, Fourier inversion and Gaussian Poisson summation. See the [original question](https://arxiv.org/pdf/math/0409480v2).

## Scope and verification

Berkovich and Garvan supply the dissection and ask for an elementary proof. This proof uses analytic tools. A separate private Lean check verifies both inequalities.

Reproduction material is included: [finite.py](finite.py). Vincent Zhu directed the research. OpenAI Codex developed and checked the argument and prepared the manuscript. A separate Codex session assessed the mathematical argument.
