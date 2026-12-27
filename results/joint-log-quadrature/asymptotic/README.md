# Uniform small-spread bounds for reciprocal powers

[LogMoment.interval_asymptotic](AstraLive/Solution.lean) proves the two-regime minimax bounds for a fixed interval $0<a<b$ of exponents and centered probability laws supported in $[-\rho,\rho]$ for sufficiently small $\rho$. The explicit positive common scale gives a uniform upper bound across the interval. Every positive common scale has a matching lower bound at two stated exponents. Both bounds have remainder at most $C\rho E[Z^2]$ for a constant depending on the exponent interval.

The constants are existential. See the [paper](../paper.pdf) for exact optimizer discussion and the separate numerical work.

[Check.lean](Check.lean) shows the declaration and prints its axioms. The pinned Lake project is licensed under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex formalized and checked this proof.
