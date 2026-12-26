# Entropy loss under projected translation

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#entropy-loss-under-projected-translation) · [Verification](#verification)

Translation followed by cellwise orthogonal projection can decrease the exact integral entropy even when the input and output are strictly positive. The paper answers the monotonicity question raised after Theorem 2 of [Einkemmer’s study](https://arxiv.org/pdf/1601.02280v2#page=13) at the scopes below.

## Every positive degree

For each degree at least one, Theorem 1 gives two fixed positive affine input cells. Every sufficiently small positive shift followed by cellwise projection keeps all traces positive and strictly decreases the integral entropy. The choice of cells and threshold can depend on degree. Jensen’s inequality gives entropy nondecrease in degree zero. Lean checks the positive-degree conclusion and the translated moment conditions.

## A quantitative degree-one example

[Prior work](../../PRIOR-WORK.md#quantitative-affine-entropy-loss)

Proposition 3 gives explicit affine cells, with shift one eighth, that lose more than 0.03 in integrated entropy. Lean checks the strict bound, positivity and both moment equations. The [rational check](check.py) gives a separate, tighter enclosure.

## A nodal Strang step

[Prior work](../../PRIOR-WORK.md#entropy-loss-in-a-nodal-strang-cycle)

Theorem 4 gives a counterexample for a full degree-one tensor nodal Strang cycle for Vlasov–Poisson transport. The scope is the specified transverse Gauss evaluation and projection with a fixed linear field solver. Initial neutrality makes the kick a second-order perturbation. Lean checks strict positivity throughout and loss greater than t/20000 for all sufficiently small positive time steps.

## Verification

[Lean supplement](lean/README.md) · [Rational checks](check.py). Independent Codex reviews support all three written arguments. The pinned Lean Comparator checked the two one-dimensional results and the specified nodal Strang step. Vincent Zhu directed the research. OpenAI Codex agents found the examples, developed the arguments, wrote the checks, drafted the manuscript and formalized the three results.
