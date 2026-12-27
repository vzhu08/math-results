# A direct evaluation of the AMRR constant term

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#a-direct-amrr-constant-term-evaluation)

For every nonnegative size, the paper gives a direct proof of Zeilberger's intended AMRR constant term with exponent $i-1$ and expansion at zero. The evaluation uses coefficient extraction, deformation and interpolation without determinant evaluation or the theorem counting totally symmetric self-complementary plane partitions. The product evaluation was known. We believe this direct chain of coefficient arguments is new based on the 27 December 2026 comparison. [Zeilberger's original note](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/amrr.html) · [Xin, Identity 1](https://arxiv.org/abs/1106.4870)

[Lean verifies](reduction/README.md) the finite reduction from the corrected constant term to the coefficient used in the written evaluation.

## Literal reversed exponents

The exponent $n-i$ in the literal online display gives constant term 1 for every nonnegative size. [Lean verifies](lean/README.md) this reversed-exponent evaluation. [Prior work](../../PRIOR-WORK.md#the-literal-amrr-exponents)

## Triangular coefficient identity

With spacing $d$, offset $0\le s<d$, arbitrary rational polynomial weights and a separate scalar per column, the paper proves a general triangular coefficient extraction identity on alternating polynomials. It recovers known weighted cases. We believe the general identity is new based on the 27 December 2026 comparison. [Lean verifies](straightening/README.md) the general rational polynomial reduction. [Prior work](../../PRIOR-WORK.md#triangular-coefficient-extraction-for-alternating-polynomials)

## Verification

The [coefficient checks](check.py) and [triangular identity checks](bridge_check.py) reproduce the finite tests. Independent AI reviewers checked the written arguments. Vincent Zhu directed the research. OpenAI Codex developed, tested and wrote the arguments and formalized the literal evaluation.
