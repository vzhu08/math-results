# How precision replaces parallel runs in arithmetic wire cost

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip)

The paper studies the maximum wire cost of a summand in sums of layered weighted automata for compatible folded tagged equality products on a line. The stated model permits multiple wire lengths and labels that skip sites.

## Cost and arithmetic precision

[Prior work](../../PRIOR-WORK.md#precision-and-the-folded-wire-cost-rate)

For compatible folded tagged equality products, the cost-rate law uses a divergence-ball maximum of the capped-span price. With grid denominator $h$, divisible corrections of modulus $m$ and positive relative error $e$, the finite precision contribution is $B=\log_2(1+\log h/(\log m+\log(1/e)))$. The rate uses its limit after normalization by block length. Exact error zero has $B=0$. The construction covers coprime $h,m$ and permits unbounded magnitudes. The result assumes the run count tends to infinity or there is a single branch.

[Lean verifies](cost-limit/README.md) the compact-space convergence step from the stated necessary and sufficient estimates.

## Retained squared mass and inverse cost

[Prior work](../../PRIOR-WORK.md#folded-wire-retained-mass-and-inverse-cost)

The written theorem gives a variational exponent for retained squared mass at fixed cost rate, including bounded run counts. For a prescribed positive finite exponent it gives the inverse cost subject to the stated assumptions.

[Lean verifies](mass-limit/README.md) convergence of the normalized negative logarithm under the dense-mesh and exponential estimate hypotheses.

## Joint Gaussian transition

[Prior work](../../PRIOR-WORK.md#folded-wire-joint-gaussian-transition)

At positive critical run rate, with precision loss $o(\sqrt n)$, the optimal score converges to the joint Gaussian probability for the active folded inequalities at the specified continuity points.

## Finite cut transport

[Prior work](../../PRIOR-WORK.md#folded-wire-finite-cut-transport)

Cut inequalities on finitely many levels imply the corresponding weighted span inequality under arbitrary monotone coordinates, with real weights and tied levels allowed.

## Capped fractional cost

[Prior work](../../PRIOR-WORK.md#folded-wire-capped-fractional-duality)

The finite capped fractional allocation problem attains its dual bound at a threshold equal to zero or one of the listed widths.

## Exact threshold attainment

[Prior work](../../PRIOR-WORK.md#folded-wire-exact-threshold-attainment)

With positive weights, capped widths and a zero profile, attaining the threshold dual bound at every budget is equivalent to realizing the required profile at every width.

## Simultaneous integer powers for bounded digits

[Prior work](../../PRIOR-WORK.md#folded-wire-simultaneous-integer-powers)

Under the stated finite digit, base, divisibility and size hypotheses, one set of weights and one numerator give the required pair-dependent correction bound for every bounded digit pair.

## Verification

Independent AI reviewers checked the written cost, retained-mass and Gaussian arguments. The [finite wire tests](wire_examples.py) and [arithmetic tests](precision_examples.py) reproduce the examples, including the six-copy comparison. Lean verifies the [fractional duality](greedy/README.md), [cut transport](transport/README.md), [simultaneous powers](simultaneous/README.md), [threshold attainment](saturation/README.md) and the two conditional steps described above. The model estimates and Gaussian transition appear as written proofs. The construction allows unbounded numerical magnitudes. Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the arguments and formalized the stated finite and conditional results.

The comparison with [Pullagurla's manuscript](https://doi.org/10.5281/zenodo.25135691) uses the accounts in [Gao](https://arxiv.org/pdf/2612.36054) and [Zhan](https://hexagonmath.org/pdf/2612.02380v1) because the primary text was unavailable.
