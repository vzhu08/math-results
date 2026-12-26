# Marked intervals and the first column of a binomial inverse

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#marked-interval-walks) · [Verification](#verification)

## Result

[Johann Cigler](https://mathoverflow.net/questions/49878) asked for a natural occurrence of the first inverse column of a signed binomial matrix. The matrix has entries $B(n,j)=(-1)^j\binom{2n+1-j}{j}$. Start with mark 1. At step $s$ choose an integer interval in $[1,s]$ containing the old mark, then choose a new mark in that interval. The number of walks ending at mark 1 after $n$ steps equals $(n+1)!\,c(n)$ for every zero-based index $n$, where $c$ is the first inverse column. The empty walk supplies the initial value.

## Verification

The [Lean package](lean/README.md) checks the equivalence between the inverse-column equations and the normalized interval recurrence for every rational sequence. The written paper supplies the counting interpretation and path bijection. The [Python check](check.py) covers indices through 38.

Vincent Zhu directed the research. OpenAI Codex developed, checked and formalized the argument and prepared the manuscript. A separate Codex session reviewed the written argument.
