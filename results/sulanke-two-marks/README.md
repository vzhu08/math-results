# A two-mark bijection for Sulanke's recurrence

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#two-marks-for-sulankes-recurrence) · [Verification](#verification)

## Result

[Tri's question](https://mathoverflow.net/questions/348907) asks for a bijective proof in at least one of dimensions two and three. The paper gives a bijective proof of [Sulanke's equation (10)](https://doi.org/10.37236/1807) in dimension two, for every $n\ge1$ and $0\le k<n$. Canonical cycle cuts of the two projections of a decorated circle give inverse maps. The marks can share a gap. Sulanke's algebraic proof of the formula and the cycle lemma are prior work.

## Verification

The proof is written. Run the [Python checker](check.py) to reproduce the two inverse identities and decoration counts through semilength 9. The exact Lean statement passed elaboration.

Vincent Zhu directed the research. OpenAI Codex developed the bijection, implemented the checks and prepared the manuscript. A separate Codex session reviewed the written argument.
