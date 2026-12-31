# Direct elements on convex polyhedra

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

Scalar continuous direct elements on convex polygons and polyhedra extend every compatible trace and reproduce polynomials. For the maximal facet parameter the interior dimension is the polynomial trace-kernel dimension.

[Screened](../../PRIOR-WORK.md#direct-serendipity).

## greedy-bound

For fixed degree and relative inradii bounded below at all positive dimensions, the value and scaled gradient are bounded by a constant times the reciprocal greedy facet product times the trace and interior-data norm.

[Screened](../../PRIOR-WORK.md#direct-serendipity-greedy-bound).

## interior-obstruction

For polynomial-reproducing reconstructions with fewer than the threshold number of interior measurements in the paper, a trace-based lower bound controls the loss of stability. Minimality is relative to the stated trace and polynomial reproduction.

[Screened](../../PRIOR-WORK.md#direct-serendipity-interior-obstruction).

The [Lean package](lean/README.md) checks the abstract lifting identity, greedy recurrence and dimension obstruction. The remaining arguments are written.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
