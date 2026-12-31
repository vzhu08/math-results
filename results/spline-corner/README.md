# Degree dependence of the isogeometric Taylor-Hood stability constant

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

For the local square patch with mean-zero degree $p$ pressure and full zero-trace degree $p+1$ velocity, the same partition and common smoothness are used in both directions. On two equal cells in each direction the squared inf-sup constant is at most $8/p$. At fixed smoothness it also decays on arbitrarily fine grids.

[Screened](../../PRIOR-WORK.md#spline-corner).

## refined-grids

At maximal common smoothness the local inf-sup constant tends to zero on equal $N$ by $N$ grids with $N\log N=o(p)$. The result leaves faster schedules and a matching estimate open.

[Screened](../../PRIOR-WORK.md#spline-corner-refined-grids).

The [Lean package](lean/README.md) checks the corner pairing, two-cell numerical inequality and coefficient estimate. The remaining arguments are written.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
