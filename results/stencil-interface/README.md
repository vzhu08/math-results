# When a local maximum test survives a change of stencil

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#stencil-interface) · [Rational example](check.py)

Vincent Zhu directed this research. OpenAI Codex agents developed the proof, wrote the exact checks and drafted the paper.

## The result

Apply a fixed finite-width filter Q to the centered second difference on the line, then divide by the squared mesh width. Assume Q has bounded real reflection-symmetric rows of sum one, limits at both ends and a bounded inverse on square-summable sequences. For each inverse column take its sum and its first moment about index zero.

A generalized local maximum test exists exactly when every column has **positive sum or both moments zero**. In this test the residual is computed from the original grid function, while maxima are tested on a local transformation agreeing with smooth functions to first order. The transformation uses boundedly many nearby entries. Its coefficients can depend on the operator globally.

The proof places residuals at ratios of the moments. The resulting polygonal function uses only nearby values because two adjoint identities cancel all distant terms. A negative column sum creates a change of slope of the wrong sign. A zero sum with nonzero first moment creates a jump. These examples defeat arbitrary nonlinear transformations with shrinking physical radii and compact-uniform agreement, even in the plane with a centered transverse difference.

## A sharp example

Keep the identity filter left of zero and use the symbol |1 + a exp(iθ)|⁴/(1+a)⁴ on the right, including zero. For 0 ≤ a < 1 this is uniformly positive for each fixed parameter. The one-dimensional test exists exactly for a < 1/2. For a ≥ 1/2 the planar construction also fails. The underlying differential operator is the ordinary Laplacian. The rows have a single fixed jump and each row is reflection symmetric. The global matrix can be nonsymmetric.

A separate positive result covers families of uniformly bounded fixed-width filters with a common positive lower symbol bound and vanishing adjacent row differences on the line. Their transformation can be chosen linear.

Run `python3 check.py` with exact fractions. It checks the columns at 1/3, 1/2 and 2/3 and a compact witness at 2/3 whose total is −4 and first moment is zero. These are examples. The paper proves the general statements.

An independent AI review supported the proof and identified why the slow-variation theorem needs a coefficient bound uniform over all meshes. The paper includes a counterexample if this assumption is removed. The results have no Lean certification or peer review.

## Scope and comparison

[Brandt (1973), pp. 685–688](https://doi.org/10.1090/S0025-5718-1973-0329289-6) asks about second-order difference operators elliptic in the sense of Thomée. Section 4.4, Proposition 4.8 (pp. 707–708) gives a positive planar result for the stencil (4.1) under (4.2), (4.27) and the variation restriction (4.30), allowing some jumps independent of the mesh size. Our counterexample uses a different stencil extending three steps in the first coordinate. It shows that uniform frozen-symbol ellipticity alone permits failure. A jump by itself does not decide the issue. [Weynans, Section 5](https://www.math.u-bordeaux.fr/~lweynans/RR8872.pdf#page=25) mentions Brandt’s method in discussion of interface convergence. [Demko, Moss and Smith (1984)](https://doi.org/10.1090/S0025-5718-1984-0758197-9) provide classical background on inverse decay.

As of December 19, 2026 we believe the inverse moment criterion and the sharp interface example are new. The negative result uses pointwise frozen-symbol ellipticity with discontinuous stencil coefficients. We could not establish the original regularity assumptions in Thomée’s 1964 article. We make no claim to settle every reading of Brandt’s question, or the general planar problem for continuous coefficients.
