# The first convex arcs of the optimal Lebesgue function

**Vincent Zhu** · Research direction · Version 2 · 29 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip) · [Checker](verify.py)

For every real polynomial interpolation grid minimizing the Lebesgue constant on the interval, all gaps are strictly concave in degrees 2 through 37. At degree 38 there are exactly two convex arcs, one in each outer gap adjacent to its interior endpoint. Each occupies between 0.0130% and 0.0131% of its gap. This answers the second question of [Białas-Cież, De Marchi and Suder, §4](https://arxiv.org/pdf/2605.23299v2#page=13).

The written proof uses the fixed-endpoint optimality theorem of [de Boor and Pinkus](https://doi.org/10.1016/0021-9045(78)90014-X) and an exact integer certificate for stationarity and curvature bounds. Run `python -B verify.py` with Python 3.7 or later. The last line reports a pass for degrees 2 through 38 and both inflection brackets. The result is computer-assisted and has written proof status.

Vincent Zhu directed the research. OpenAI Codex developed and checked the proof, with separate AI review. [Dated comparison](../../PRIOR-WORK.md#the-first-convex-arcs-on-optimal-grids)

[Version 1 immutable release](https://github.com/vzhu08/math-results/releases/tag/catalog-2026-12-29-27f3bc9)

## Sharp remainder for the minimum constant

For $N$ nodes let $H_N$ be the minimum Lebesgue constant and set $B_N=(2/\pi)(\log N+\gamma+\log(4/\pi))$. Theorem 1 gives $N^2(H_N-B_N)=(\pi/16)\log N+b+O(1/\log N)$, where $b$ is the absolutely convergent expression in equation (2). The logarithmic term disproves the $O(N^{-2})$ expectation in Brutman's Remark 3. [Dated comparison](../../PRIOR-WORK.md#sharp-remainder-for-the-minimum-lebesgue-constant)

## Minimizing node and weight profiles

Map the node hull onto $[-1,1]$. Theorem 2 gives the uniform first correction to the extended Chebyshev positions with error $O(1/(N^2\log^2 N))$. The largest displacement has order $1/(N^2\log N)$. The theorem also gives the first correction for absolute barycentric weights relative to the Chebyshev weights, normalized at the middle index. [Dated comparison](../../PRIOR-WORK.md#profiles-of-minimizing-interpolation-nodes)

## Eventual curvature transition

For all sufficiently large degrees, exactly the first $J$ gaps from each end contain a convex arc, each with one inflection. At optimal height $H$, the count per end is $J=\lfloor 3H/\pi-1/2-(12\log 2+6)/\pi^2+o(1)\rfloor$. The error inside the floor allows a one-gap ambiguity near an integer. [Dated comparison](../../PRIOR-WORK.md#eventual-optimal-grid-curvature-transition)

The new asymptotic results have reviewed written proofs.
