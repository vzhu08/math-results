# Stable trigonometric quadrature on perturbed grids

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#stable-quadrature-on-perturbed-grids) · [Verification](#verification)

## Result

For an odd equispaced grid of $2N+1$ points, move point $j$ by $\delta_j$ grid spacings with $|\delta_j|\le \alpha<1/2$. The weights of the mean of the order-$N$ trigonometric interpolant have absolute sum at most $\cos(\pi\overline{\delta})/\cos(\pi\alpha)$. Consequently the quadrature converges to the true mean for each continuous periodic function, uniformly over the allowed grids. The upper bound $\sec(\pi\alpha)$ has the sharp leading growth for the supremum over all grid sizes as $\alpha$ tends to $1/2$. The paper leaves the fixed-$\alpha$ optimum open and makes no claim about convergence of the full interpolant or positivity of the weights.

This addresses the continuous-quadrature question of [Austin and Trefethen](https://arxiv.org/abs/1612.04018v1) and [Austin's Conjecture 3.14](https://www.mcs.anl.gov/~aaustin/pubs/DPhilThesis.pdf#page=97).

## Verification

This is a written proof. The [Python checker](check.py) reproduces 36 exact rational mass checks and 7,030 floating-point diagnostics, including near-collision grids. Four exact Lean statements passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed and reviewed the argument, implemented the checker and prepared the manuscript.
