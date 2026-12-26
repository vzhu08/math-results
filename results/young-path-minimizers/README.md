# Paths minimizing the number of paths below them

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#paths-minimizing-the-number-of-paths-below-them) · [Verification](#verification)

## Result

[Mari](https://mathoverflow.net/questions/331279) asks which monotone lattice paths between fixed endpoints of a rectangle and with fixed area minimize the number of paths weakly below them. A strict integer-midpoint inequality yields a bound on the run products of any minimizer and of its transpose. A coprime-pair encoding bounds the number of retained prefixes. After rejecting infeasible areas, the resulting procedure returns every minimizer, including ties, in time polynomial in the explicit length of a path. A simpler direct description of individual minimizing shapes remains open.

## Verification

This is a written proof. The [Python checker](check.py) reproduces the small cases, including infeasible inputs and ties, and checks strict midpoint comparisons. The exact Lean statement passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed the rule, checked examples and wrote the paper. A separate Codex session reviewed the written argument.
