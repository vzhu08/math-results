# Unbounded growth in Life with three-step majority memory

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#life-with-three-step-memory)

## Result

Two finite configurations give unbounded growth in Life with three-step majority memory. One starts with 19 cells and gives at least 32n cells at every step from 1398 + 576n onward. The other starts with 87 cells and gains exactly three cells every sixteen steps from the third state onward. See the [original question](https://doi.org/10.1142/8119).

## Scope and verification

The model is the stated three-step specialization of Alonso-Sanz’s memory rule. Both growth claims passed private Lean checks. The full-history problem and seed minimality are outside the result.

Reproduction material is included: [growth.py](growth.py). Vincent Zhu directed the research. OpenAI Codex developed and checked the argument and prepared the manuscript. A separate Codex session assessed the mathematical argument.
