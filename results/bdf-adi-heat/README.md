# Starting values for BDF-ADI on the periodic heat equation

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

On the unfiltered odd square Fourier grid for periodic heat, the stated Douglas-Gunn schemes at orders three through six fail to have mesh-uniform arbitrary-history bounds.

[Screened](../../PRIOR-WORK.md#bdf-adi-heat).

## third-window

Order three satisfies a pointwise root condition. The written finite-window estimate and the bounded-start test apply to the realized grid symbols. The exact heat samples and the stated fixed Richardson combinations give bounded starts.

[Screened](../../PRIOR-WORK.md#bdf-adi-heat-third-window).

## diagonal-growth

On the stated diagonal modes, the paper excludes rational starting multipliers that avoid instability. It gives a fixed real analytic initial temperature whose exact starting samples yield divergence among the last $s$ steps before time one.

[Screened](../../PRIOR-WORK.md#bdf-adi-heat-diagonal-growth).

The [Lean package](lean/README.md) checks the scalar arbitrary-history obstruction. The remaining arguments are written.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
