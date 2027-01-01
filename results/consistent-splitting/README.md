# Steady singularity of the consistent splitting equations

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

For the direct consistent splitting discretization, explicit conforming polynomial trial spaces on a rectangle give a singular steady system at squared half-width $14/3$, with either a positive or zero Stokes inf-sup constant. Other widths in these examples give steady uniqueness. Individual positive time-step updates are unique.

[Believed novel](../../PRIOR-WORK.md#consistent-splitting).

## prescribe

A conforming polynomial construction prescribes any compatible boundary load while preserving the divergence pairing and scaling the velocity energy by a fixed factor. This contribution is written.

[Believed novel](../../PRIOR-WORK.md#consistent-splitting-prescribe).

## nested

Nested conforming polynomial spaces are strongly dense and uniformly Stokes stable, with a singular steady system at every level. The construction modifies a new harmonic direction at each level. This contribution is written.

[Believed novel](../../PRIOR-WORK.md#consistent-splitting-nested).

The [Lean package](lean/README.md) checks the separated derivative and integral tests for the critical rectangle. The remaining arguments are written.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
