# Separation and failure counts for Jacobi NAG nodes

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

For pure Jacobi parameters $s=0,t=16$ at $n=2$, the first upper comparison reverses with all nodes internal. The identification of the explicit rational recurrence with the NAG construction is written.

[Believed novel](../../PRIOR-WORK.md#nag-jacobi).

## failure-counts

In the pure Jacobi family $s,t>-1$, strict comparisons hold for every degree exactly when both parameters are at most $5/2$. The failure counts are $nH(t,s)+O(1)$ and $nH(s,t)+O(1)$, where $H(a,b)$ vanishes for $a\le5/2$ and equals $(a-5/2)/(a+b-1)$ otherwise.

[Believed novel](../../PRIOR-WORK.md#nag-jacobi-failure-counts).

The [Lean package](lean/README.md) checks the two ordered polynomial root lists and their reversal. The remaining arguments are written.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
