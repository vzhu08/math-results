# Three cycle counts under opposite shifts

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#three-cycle-counts-under-opposite-shifts) · [Verification](#verification)

## Result

[Chao-Ming Jian](https://mathoverflow.net/questions/250617) asks for the joint polynomial of the cycle counts of $p$, $p\xi$ and $p\xi^{-1}$ as $p$ ranges over all permutations. First count colorings using words of triples. Equal color histograms before and after the shift give an explicit product of factorials for each fiber and a fractional orbit sum. The histogram formula applies to every shift permutation. For a full cycle, the second formula contracts a trace against determinant coefficients and recovers the three-variable polynomial. The finite sums may grow with the cycle length. The paper gives an arithmetic bound with two color dimensions fixed.

## Verification

The proofs are written. The [Python checker](check.py) reproduces 621 totals, 6,487 fibers and 180 determinant-formula evaluations. Both exact Lean statements passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed and checked the arguments and prepared the manuscript. A separate Codex session reviewed both proofs.
