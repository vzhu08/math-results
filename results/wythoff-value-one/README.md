# A finite-state rule for Wythoff value one

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#wythoff-value-one)

## Result

A 165-state rule classifies every pair of pile sizes with Grundy value one in ordinary Wythoff Nim, including equal and empty piles. See the [original question](https://sites.math.rutgers.edu/~zeilberg/math640_12.html).

## Scope and verification

The paper credits Blass and Fraenkel and compares the classification with Nivasch’s work. Private Lean verification covers the classification and the finite rule. No practical runtime or state minimality claim.

Reproduction material is included: [cert.py](cert.py). Vincent Zhu directed the research. OpenAI Codex developed and checked the argument and prepared the manuscript. A separate Codex session assessed the mathematical argument.
