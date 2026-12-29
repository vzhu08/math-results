# The first convex arcs of the optimal Lebesgue function

**Vincent Zhu** · Research direction · Version 1 · 29 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip) · [Checker](verify.py)

For every real polynomial interpolation grid minimizing the Lebesgue constant on the interval, all gaps are strictly concave in degrees 2 through 37. At degree 38 there are exactly two convex arcs, one in each outer gap adjacent to its interior endpoint. Each occupies between 0.0130% and 0.0131% of its gap. This answers the second question of [Białas-Cież, De Marchi and Suder, §4](https://arxiv.org/pdf/2605.23299v2#page=13).

The written proof uses the fixed-endpoint optimality theorem of [de Boor and Pinkus](https://doi.org/10.1016/0021-9045(78)90014-X) and an exact integer certificate for stationarity and curvature bounds. Run `python -B verify.py` with Python 3.7 or later. The last line reports a pass for degrees 2 through 38 and both inflection brackets. The result is computer-assisted and has written proof status.

Vincent Zhu directed the research. OpenAI Codex developed and checked the proof, with separate AI review. [Dated comparison](../../PRIOR-WORK.md#the-first-convex-arcs-on-optimal-grids)
