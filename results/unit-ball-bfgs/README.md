# Summable trial steps for BFGS on the unit ball

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#summable-trial-steps-for-bfgs-on-the-unit-ball) · [Verification](#verification)

## Result

The paper proves [Guo and Lewis's Conjecture 7.3](https://arxiv.org/pdf/1802.06453v1#page=19) for their line-search-free recurrence on the unit ball. For every finite dimension, with a unit initial vector and symmetric positive definite initial matrix $H_0$, the sum of trial step lengths is at most $2\operatorname{tr}H_0$. Thus the trial lengths tend to zero. Equality occurs in dimension one.

The proof expands the trace drop as a bound for each step and sums it along the recurrence. It concerns the trial recurrence at a fixed point and gives no convergence rate, matrix decay result or result for accepted line-search steps.

## Verification

This is a written proof. The [Python checker](check.py) reproduces 120 rational updates in six dimensions and 27 equality checks. The exact Lean statement passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed and reviewed the argument, implemented the checker and prepared the manuscript.
