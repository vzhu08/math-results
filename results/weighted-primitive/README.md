# A sharp inequality for a weighted primitive

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#weighted-primitive-inequality) · [Verification](#verification)

## Results

For a continuous real function $f$ on $[0,1]$, let $F(r)=\int_0^r tf(t)\,dt$, and use the norm and distance for the measure $r\,dr$. Theorem 1 gives the best constant $A$ in
$$
4\int_0^1 F(r)^2\,\frac{dr}{r}+F(1)^2\le A\|f\|^2.
$$
The sharp constant lies between $1.0986702957852257$ and $1.0986702957852258$. The theorem characterizes it by a convergent series equation and identifies all extremizers. The same equation gives a second root $B$ between $0.1888843198743729$ and $0.1888843198743730$. The deficit bounds the squared distance to the extremizing line with optimal coefficient $A-B$. Equality holds precisely on the span of the two modes.

## Proof and prior work

A square identity gives sharpness. Subtracting the contributions of two orthogonal modes from the integral kernel gives a squared residual norm less than $B^2$, which proves the optimal stability constant. [Lira’s answer](https://mathoverflow.net/a/364994) gives the numerical value of $A$, and [an earlier Lean statement proposal](https://github.com/lefttosolve2/open-math-agents/pull/130358) gives its equation in a reciprocal parameter. The [dated comparison](../../PRIOR-WORK.md#weighted-primitive-inequality) also records the relation to the classical radial Robin problem.

## Verification

This is a written proof reviewed by independent Codex sessions. OpenAI Codex investigated the inequality, developed the argument, checked the rational bounds and drafted the manuscript under Vincent Zhu's research direction. Run `python -B check.py` for the exact rational root brackets and the kernel bound used in the paper. The separate Lean statement was type-checked privately. The result has no Lean proof.
