# Two hypergeometric logarithm sums of Piezas

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#two-logarithm-sums-of-piezas) · [Verification](#verification)

## Result

The paper proves both identities in [Tito Piezas III's Questions 1 and 2](https://math.stackexchange.com/questions/2084716) for every integer $k\ge3$. Each hypergeometric series is identified with a real integral and a principal-logarithm sum over the roots of $x^k-x+1$. A reciprocal substitution gives beta integrals term by term, and simple-root partial fractions produce the logarithms. The contribution is a proof of the first identity for arbitrary degree and a joint derivation. Question 3 is outside the paper's scope.

## Verification

The proof is written and was independently reviewed in a separate Codex session. The [Python checker](check.py) runs 1,280 exact polynomial moment comparisons, plus numerical diagnostics of the series, integrals and principal logarithms. The full Lean statement passed elaboration.

Vincent Zhu directed the research. OpenAI Codex developed and checked the derivation and prepared the manuscript.
