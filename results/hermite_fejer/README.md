# Sharp positivity intervals for the Gaussian weight at Chebyshev points

**Vincent Zhu** · Research direction · 19 December 2026 · Version 1

[Preprint](fejer.pdf) · [LaTeX](fejer.tex) · [Prior work](../../PRIOR-WORK.md#gaussian-weights-at-chebyshev-points) · [Rational certificate](signs.py)

## Result

Use the density $e^{-x^2}$ on $[0,c]$ and integrate the polynomial
interpolant at the mapped zeros of $T_n$ or $U_n$. For each family
**all weights at all orders are strictly positive exactly when
$0<c<c_*$**. The critical length is the first zero of one weight.

| Family | First weight to vanish | Certified interval for $c_*$ |
| --- | --- | --- |
| First kind | Largest node, order 3 | $(1.8703597804,1.8703597805)$ |
| Second kind | Largest node, order 4 | $(2.2211064678,2.2211064679)$ |

At the threshold only that weight vanishes. At every larger length
some weight is negative. Individual larger orders can remain positive.

## Argument

Subtract the density at a node before integrating its cardinal
polynomial. What remains involves one Chebyshev polynomial times a
divided difference. A variation bound and integration by parts give
uniform positivity from order 90 on the required intervals.
This estimate also gives eventual positivity for every strictly
positive continuously differentiable density on the closed interval
whose derivative has bounded variation.

For orders 1 through 89 the Bernstein basis controls whole intervals
in the squared length. Derivative signs isolate the two critical
zeros. A concavity argument and decreasing two-node means rule out
a return to simultaneous positivity.

## Evidence

Run `python -B signs.py` in this directory with assertions enabled.
Only the Python standard library is required. Integer sign checks
validate every suggested root bracket. Rounding, Taylor and node
errors are bounded in Section 3. The calculation covers 4,005 weights
in each family and refines the two critical zeros by rational bounds
on square roots.

This is a written proof with exact finite computations. A separate
AI review supported the main argument and the wider initial brackets.
The narrow intervals come from the final direct radical checks.
No Lean verification or peer review is claimed.

## Comparison on 19 December 2026

[Gautschi, 1997, end of Section 3.3, p. 112](https://www.cs.purdue.edu/homes/wxg/selected_works/section_07/152.pdf)
conjectured existence of suitable cutoffs in $(1,2)$ and $(2,3)$.
He proved that the largest-node first-kind weight at order three is
negative at length two and reported second-kind positivity at that
length through order forty. The question here is the exact onset
of failure and whether all-order positivity can ever return.
We believe the uniform proofs and sharp thresholds are new, with
moderate confidence. The unweighted Fejér rules and the Jacobi
questions in Section 4 have different densities. No matching proof
was found in citing papers, equivalent searches or Is It Solved.

Vincent Zhu directed the research. OpenAI Codex agents identified
the question, developed and reviewed the argument, performed the
computations and prepared the article and code.
