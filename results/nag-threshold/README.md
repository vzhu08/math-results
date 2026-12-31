# Gradient correction in generalized NAG-C

[Preprint](threshold.pdf) | [LaTeX source](threshold.tex) | [Source archive](threshold-source.zip)

For generalized NAG-C with momentum $k/(k+\alpha)$, $\alpha\ge3$, initialized at $x_0=y_0$ on a smooth Euclidean convex objective with a minimizer, half correction and $sL\le1$ give objective-gap order $N^{-2}$ and best squared-gradient order $N^{-5/2}$. The dimension-independent gradient exponent is sharp, with examples that may vary with horizon. Below half and above zero a three-dimensional infinite trajectory can keep both quantities away from zero.

[Believed novel](../../PRIOR-WORK.md#nag-threshold).

The [Lean package](lean/README.md) checks the two sequence-level upper bounds at half correction. The paper supplies additional written arguments.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
