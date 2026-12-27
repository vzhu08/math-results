# Sharp heights for a family of width-two integer catalysts

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#sharp-heights-for-width-two-integer-catalysts)

## Exact minimum and leading constant

For the width-two family in [Liu and Liu, Proposition 6.2](https://hexagonmath.org/pdf/2612.08714v1), the least coefficient height satisfies $H_m\sim 2^{-1/3}18^m$. The first three minima are $16$, $256$ and $5859$. From $m=4$ onward the paper reduces the minimum to an explicit problem in three positive integers and classifies all minimizers up to signed coordinate and site permutations. The auxiliary tensor is returned exactly at fixed width. The entries of the three linear maps are unrestricted.

## Integral orbit

[Prior work](../../PRIOR-WORK.md#integral-orbit-of-width-two-catalysts)

Every feasible catalyst in this family is an integral multiple of the two-term diagonal tensor with coefficients $27^m$ and $-8^m$, in three unimodular bases. The paper derives the integral bases from the individual blocks of the return maps.

## Conditional real frame lower bound

[Prior work](../../PRIOR-WORK.md#conditional-real-frame-lower-bound)

[Lean checks](lean/README.md) the lower bound $A(B-H)^2\le 2H^3$ under the normalized real frame, determinant, shape and eight-entry hypotheses. The proof of the integral orbit that lets the paper apply this bound is written.

## Conditional candidate filters

[Prior work](../../PRIOR-WORK.md#conditional-catalyst-height-candidate-filters)

[Lean checks](filters/README.md) seven inequalities for the paper's real candidate variables when the cost, order and cutoff hypotheses hold. The integer search and its complexity bound are written.

## Oscillating second term and exact algorithm

[Prior work](../../PRIOR-WORK.md#second-term-and-exact-catalyst-height-algorithm)

Set $A=8^m$, $x=2^{1/3}(3/2)^m$, $f=3x-\lfloor3x\rfloor$ and $d=\lceil3x\rceil-3x$. For $W=2H_m/A$, the paper gives $W=x^2+x\min(fx,\sqrt{dx/3})+O(x)$. It also gives an exact evaluation using a bounded number of integer arithmetic and root calls on integers with $O(m)$ bits.

## Verification

The [exact evaluator](check_height.py) and [five regression tests](test_height.py) reproduce the finite checks. [Lean verifies the arithmetic minimum 16](sixteen/README.md) for the first parameter in the integer-frame model. The orbit reduction, remaining integer minima, leading constant, second term and algorithm are written results. Independent AI reviewers assessed the written arguments. Vincent Zhu directed the research. OpenAI Codex developed and checked the mathematics, wrote the programs and manuscript, and formalized the linked statements.
