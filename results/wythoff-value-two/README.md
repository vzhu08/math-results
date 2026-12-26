# Fibonacci digits and Wythoff value two

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#wythoff-value-two)

## Result

A 6,711-state Fibonacci-digit construction recognizes the positions of Grundy value two in ordinary Wythoff Nim. The paper gives the table generation and local closure argument. See the [original question](https://sites.math.rutgers.edu/~zeilberg/math640_12.html).

## Scope and verification

Nivasch’s work provides the starting comparison. Earlier variants change the legal moves. The classification and bounded finite-state existence were checked privately in Lean. The paper makes no claim of state minimality.

Reproduction material is included: [generate.cpp](generate.cpp) · [verify.py](verify.py). Vincent Zhu directed the research. OpenAI Codex developed and checked the argument and prepared the manuscript. A separate Codex session assessed the mathematical argument.
