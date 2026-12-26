# Real column selection versus volume sampling

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#real-column-selection-versus-volume-sampling) · [Verification](#verification)

## Result

[Problem 4.7 of the Simons workshop report](https://arxiv.org/pdf/2602.05394v3#page=36) asks how tight the volume-sampling estimate is relative to optimal column selection. Theorem 1 bounds the worst real orthogonal orientation for arbitrary positive spectra. With two distinct levels and both multiplicities at least two, it proves a strict improvement on the volume-sampling mean. The refined split bound is attained exactly when the smaller multiplicity is two and three divides the dimension.

## Real inverse Frobenius guarantee

Theorem 2 gives an improved existence guarantee for an invertible row basis of a real orthonormal frame. The same dimension criterion characterizes attainment of this bound. The paper proves the two-row squared-minor contraction in Lemma 3 and the projector profile and marginal identities in Lemma 4. It leaves the exact arbitrary-spectrum optimum and the general best lower ratio open.

## Verification

The results are written proofs reviewed in a separate Codex session. The [Python checker](check.py) verifies 72 integer frames, three attaining examples and 18 exact trace comparisons. Four exact Lean statements were typechecked. Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, ran the checks and prepared the paper.
