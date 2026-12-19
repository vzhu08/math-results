# A sharp overshoot bound after four FGM updates

Vincent Zhu (research direction) · 19 December 2026 · Version 1

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Integer interval certificate](check.py) · [Prior work](../../PRIOR-WORK.md#five-gradient-queries-under-nesterov-acceleration)

## Result

Let $f$ be differentiable and convex with $L$-Lipschitz gradient and a
minimizer within distance $R$ of $x_0$. Run Nesterov’s fast gradient
method with $t_0=1$, $t_{k+1}=(1+\sqrt{1+4t_k^2})/2$ and the usual
extrapolation coefficients $(t_k-1)/t_{k+1}$. Write the first four
coefficients as $0,a,b,c$. Put $C=4+a+b+ab$ and $r=c(1+b+ab)$.

After four updates, in every positive dimension,

$$
\max\min_{0\le i\le4}\|\nabla f(x_i)\|^2
=\max\|\nabla f(x_4)\|^2
=(r/C)^2 L^2R^2 .
$$

The normalized value is approximately 0.029184501651825. At equality
the first four gradients coincide and the fifth equals $-r$ times the
first. A one-dimensional Huber function attains both maxima. The
trajectory reaches the clipping threshold at the fourth query and
crosses the minimizer on the next extrapolation. This concerns the
points where the method queries gradients. It does not cover gradients
at the subsequent descent outputs or the remaining horizons.

## Prior work and novelty

**Believed novel** · 19 December 2026 · Moderate confidence

[Yi Du, Scope, equations (2)–(5) and Table 1](https://arxiv.org/pdf/2608.26719v1#page=3)
left the analytical values for horizons two through six open and gave
the Kim–Fessler upper bound 0.0372478605 at four. Du also reported an uncertified numerical PEP estimate of 0.0291845018. [The earlier four-query result](https://isitsolved.com/claims/5823)
treats three updates. Its constant-gradient equality pattern changes
at the next update. We believe the exact fourth-horizon value, the
matching last-query bound and the equality characterization are new.
The interpolation inequality and Huber function are standard.

## Verification

The proof uses smooth convex interpolation on the five query points
and the minimizer. The certificate imposes balance at every node and
a null vector determined by the signed gradient pattern. The five
remaining pivots are strictly positive. Run `python -B check.py` with
Python 3.8 or later and assertions enabled. The program uses standard
library integer arithmetic. Floating point is used only for display.
An independent Codex reader checked the argument and reran the interval certificate. No Lean verification is claimed.

OpenAI Codex agents located the question, developed the certificate,
checked its arithmetic and drafted the paper under Vincent Zhu’s
research direction.
