# Sharp first-order error growth for recursive matrix multiplication

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#sharp-first-order-error-growth-for-recursive-matrix-multiplication)

## Result

For the fixed 48-product recursion of [Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2603.18699v3), take real inputs normalized in Frobenius norm. The paper studies maximum-entry error when every scalar operation may be independently perturbed by a relative factor of magnitude at most \(u\). The worst first-order coefficient has sharp growth exponent \(\log_{16}\rho\approx1.412603\) in the matrix dimension, with \(\rho\) about \(50.227682\).

## Scope

The bound treats stationary recursion to scalar leaves, fixed linear circuits and separate recursive children. Ordinary deterministic rounding inherits the upper bound at each fixed depth. The matching lower bound uses independently selected perturbations. The paper makes no depth-uniform claim on the higher-order remainder.

## Verification

The pinned Lean Comparator verifies the conditional recursion, given the one-level Hilbert-space estimate, a scalar equality witness, and the specified base case and recurrence. The numerical DPS certificate, gate-error derivation and first-order exponent remain written. See the [checked declaration](lean/README.md). A [second checked declaration](weighted/README.md) derives the one-level Hilbert estimate from weighted scalar quadratic bounds and proves the conditional all-depth bound and leaf-only equality.

The [exact certificate](certificate.py) checks 4,096 coefficient identities and all 16 one-level output bounds from the [coefficient data](dps.txt). The [benchmark](benchmark.py) checks selected rational witnesses and a dyadic denominator example. Vincent Zhu directed the research. OpenAI Codex developed the arguments, implemented the checks, drafted the manuscript and formalized the conditional recursion. A separate Codex session reviewed the written argument.
