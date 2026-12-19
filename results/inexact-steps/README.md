# Prescribed step sizes with relative gradient errors

Vincent Zhu (research direction) · 19 December 2026 · Version 1

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Exact examples](check.py) · [Prior work](../../PRIOR-WORK.md#relative-gradient-errors-with-prescribed-steps)

## Result

For every fixed $0<\varepsilon<1$, optimizing a predetermined list of
steps in memoryless inexact gradient descent cannot improve the worst-case
order $LR/N$ for the minimum squared true gradient norm. The initial
objective gap is at most $R$ and the function is convex with $L$-Lipschitz
gradient. The relative error is bounded by $\varepsilon$ times the true
gradient norm.

For any $N\ge1$ and any real list of $N$ steps, one deterministic oracle
and one separable objective give

$$
\min_{0\le i\le N}\|\nabla f(x_i)\|^2\ge
\frac{LR}{(N+1)(2^m-1)+1/2},\qquad
m=\left\lceil\frac{\log(4/\varepsilon^2)}{\log(1+\varepsilon^2/16)}\right\rceil.
$$

The dimension is $m+2$, independent of the horizon. Before each long step
the oracle uses the allowed error to increase the magnitudes of successive
Huber coordinates. Together they allow the oracle to omit the base
coordinate on that step. The objective and oracle may depend on the list.
The lower constant can be very small. This is an asymptotic obstruction
and leaves adaptive step selection open. Section 4 gives a simpler planar
example at errors of at least $1/\sqrt2$ with call-dependent replies.
Section 5 gives a separate objective-gap consequence under an initial
radius bound.

## Prior work and novelty

**Believed novel** · 19 December 2026 · Moderate confidence

[Kamri, Hendrickx and Glineur, Conjecture 5.4](https://arxiv.org/pdf/2507.20773v2#page=19)
report fitted exponents above one at errors 0.1, 0.3 and 0.5.
[Vernimmen and Glineur, Theorems 3.1–3.2](https://arxiv.org/pdf/2506.17145v2#page=31)
treat constant steps, including a Huber example. [Zhao](https://arxiv.org/abs/2610.00156)
treats one step. [Vasin and Gasnikov, Theorem 4.1](https://arxiv.org/pdf/2611.38643#page=7)
study final distance on strongly convex quadratics with affine errors.
Their [earlier Theorem 10.2(ii)](https://arxiv.org/pdf/2603.12376v1#page=19)
claimed a power obstruction for the final function gap under a radius bound.
Its proof uses a reduction the authors later flagged in
[Remark 2.1](https://arxiv.org/pdf/2611.38643#page=5).
We believe the lower bound for all prescribed lists under the initial-gap
and minimum-gradient criterion, and the construction in fixed dimension
for each tolerance, are new. We claim no general priority for the
function-gap obstruction.

## Verification

The proof is written. A separate AI reviewer supported the main theorem
including reuse of coordinates and overlap of several intervals in one
step. A further review checked the planar example. Run
`python -B check.py` for 78 exact examples with geometric intervals and
1,296 planar schedules. These tests illustrate the argument. There is
no Lean verification.

OpenAI Codex agents identified the problem, developed and reviewed the
proof, tested examples and drafted the paper under Vincent Zhu’s direction.
