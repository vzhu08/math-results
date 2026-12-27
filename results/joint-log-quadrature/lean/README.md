# A common denominator for two reciprocal moments

[LogMoment.common_denominator](AstraLive/Solution.lean) treats a centered real probability law supported on $|t|\le \rho\le 1/16$. Write $s=E[t^2]$, $d=1-4s/3$, $U=E[(1+t)^{-1}]$ and $V=E[(1+t)^{-2}]$. It proves the two signed error bounds at $d$ and a uniform lower bound for the maximum of the two absolute reciprocal-moment errors over nonnegative denominator choices.

The verification covers the small-support moment inequalities. Limiting and specific logarithmic integral comparisons are outside this declaration.

[Check.lean](Check.lean) shows the exact declaration and prints its axioms. Use the pinned Lake environment. The standalone Lean package is licensed under [Apache-2.0](LICENSE).
