# Placing competing wire networks in arithmetic tensor geometry

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#terminal-flow-duality-for-competing-wire-networks)

## Terminal-flow duality

For a finite weighted network, price each edge by its weight times its Euclidean length. A branch price minimizes this sum over the additional sites. Its support function is determined by the attainable terminal divergences, where each edge can carry a vector of norm at most its weight and additional sites have zero divergence. Inclusion of terminal-divergence bodies characterizes a uniform comparison of one target with all competing branches, allowing a diameter error. The written result permits zero capacities and disconnected graphs.

## Strict two-hub criterion

[Prior work](../../PRIOR-WORK.md#strict-two-hub-savings-for-arbitrary-terminal-sites)

For matching wires with positive weights and all spokes charged, strict advantage over every two-hub branch holds exactly when common unit directions make each branch's signed weighted sum longer than its hub-edge capacity. [Lean checks this equivalence](two-hubs/README.md) for arbitrary terminal sites in a nontrivial finite-dimensional real inner product space.

## Sharp planar three-wire gaps

[Prior work](../../PRIOR-WORK.md#sharp-planar-gaps-for-three-wires)

Three cyclic cuts attain a sharp normalized gap on a shifted hexagon and strictly beat every placement with a common point on the three target segments. For all six signed cuts a regular hexagon attains the sharp normalized gap $2/21$ at hub capacity $2/7$. The paper gives the full formulas in their stated parameter ranges. These are written results about the geometric certificate.

## Conditional finite error floor

[Prior work](../../PRIOR-WORK.md#conditional-finite-entropy-floor-for-wire-placement)

The paper applies the geometric bounds using the stated arithmetic tensor geometry and amplification hypotheses, with Gaussian mean width as divisor. In its six-branch example at $n=1024$ and $B=Q=1$, those hypotheses force relative error above $1-2^{-36}$. [Lean checks only the finite entropy implication](entropy-floor/README.md) from its stated amplified premise. The tensor comparison, finite application and asymptotic rate are written.

## Verification

The [exact rational checks](check_examples.py) verify the shifted example, all twelve signed routings in the finite hexagon example, and the arithmetic deduction conditional on the entropy bound. Independent AI reviewers assessed the written arguments. Vincent Zhu directed the research. OpenAI Codex developed, tested and formalized the claims and prepared the manuscript.
