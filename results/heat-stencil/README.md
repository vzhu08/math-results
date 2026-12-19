# A stable heat step without a fixed-stencil maximum principle

Vincent Zhu · Research direction · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Verification](#verification) · [Prior work](../../PRIOR-WORK.md#fixed-stencil-local-maxima)

Can a local change of the measured quantity recover a maximum principle for every stable heat scheme? Under fixed grid radii, **no**. The explicit step with centered weights $(-1,-1,20,64,20,-1,-1)/100$ and $k=0.07h^2$ is power bounded in the maximum norm. Yet no transform of any fixed finite stencil gives the strict comparison in the paper if it agrees with smooth input up to an error tending uniformly to zero on compact sets.

This answers the fixed-stencil version of [Brandt's question on page 717](https://www.jstor.org/stable/2005504). The transform may be nonlinear, depend on position and use both past and future values. The original text leaves the radius informal. Growing stencils remain outside the result. We believe the fixed-stencil obstruction is new, with [moderate confidence](../../PRIOR-WORK.md#fixed-stencil-local-maxima).

## Verification

The proof is written and received a separate AI review. It has not been peer reviewed.

* Run `python3 edge.py` here to check that all 17 leftmost coefficients at power 1865 are negative. This [exact example](edge.py) illustrates the arbitrary-width argument of Lemma 3.
* [AstraLive.no_escape](AstraLive/Solution.lean) passed the Lean 4.36.0 Comparator. It proves a finite maximum contradiction assuming a high point, a boundary gap and strict improvement at every positive interior point. It does not prove power stability, the pulse construction or the two-dimensional extension. To check the file in a Mathlib v4.36.0 project run `lake env lean AstraLive/Solution.lean` from the directory containing the copied file. See the [verification guide](../../VERIFY.md).

Vincent Zhu directed the research. OpenAI Codex agents located the question, devised the counterexample, wrote the proof and checks and reviewed the argument.
