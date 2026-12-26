# A relative upper bound for a dyadic series

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#a-relative-upper-bound-for-a-dyadic-series) · [Verification](#verification)

## Result

For every real $a,b>1$, the series $\sum_{i\ge0}a^i b^{-2^i}$ admits an explicit upper bound with relative excess at most $\delta$, for each $0<\delta\le1$. With $R=1+1/\delta$, the bound uses at most $1+\lceil\log_2(1+2\log R/\log(1+\delta))\rceil$ explicit summands and simple geometric allowances. For $a\ge R^2$, at most three explicit terms suffice. These are counts in exact real arithmetic.

The coefficient gaps also prevent an eventual finite shift recurrence whose last multiplier stays nonzero. The analytic consequence on intervals follows from [Adamczewski, Dreyfus and Hardouin](https://arxiv.org/abs/1910.01874), Case M. The paper makes no claim about individual values or unrestricted closed forms.

## Verification

This is a written proof. The [Python checker](check.py) checks 745 exact rational cases, including cutoff and equality cases. The exact Lean statement passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed the argument, checked it and wrote the paper. A separate Codex session reviewed the proof brief.
