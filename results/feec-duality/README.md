# Endpoint duality on a periodic spline grid

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

## endpoint-duality

The two optimal constants in Assumption 13 cannot stay bounded on the conforming square periodic spline grids. At fixed lower degree $p$, when $N\ge4p2^n$ both are at least $n/\sqrt5$. The kernel includes constant fields. This concerns the assumption in [Carlier, Campos Pinto and Fambri](https://doi.org/10.1093/imanum/drae047), with the actual midpoint iteration and conditional convergence theorem separate.

## physical-kernel

For each fixed lower degree $p$, both constants equal $\log N+b_p+O_p(1/N)$, with a formula for $b_p$ and leading coefficient one. The error is uniform in cell position and testing direction before maximizing.

The [Lean package](lean/README.md) checks the fixed-constant duality equivalence and mixed norm lemma.

[Endpoint comparison](../../PRIOR-WORK.md#feec-duality-endpoint-duality) | [Expansion comparison](../../PRIOR-WORK.md#feec-duality-physical-kernel)

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the argument, drafted the paper and formalized the stated Lean scope.
