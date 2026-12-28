# The sharp threshold for primitive length multiplicities on closed hyperbolic surfaces

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

## Sharp primitive length discrepancy

For closed, connected, oriented surfaces of curvature −1, let $D(T)$ sum the absolute differences of primitive length multiplicities through length $T$, counting both orientations. If the primitive length spectra differ, $D(T)\ge c\exp(T/2)/T$ for all sufficiently large $T$, with $c>0$ depending on the pair. The paper constructs a pair with $D(T)=O(\exp(T/2)/T)$, attaining the order. This establishes sharpness in dimension two for the threshold studied by [Kelmer](https://arxiv.org/abs/1108.2977).

[Prior work](../../PRIOR-WORK.md#sharp-primitive-length-discrepancy)

## Structure at the critical scale

For existing surface pairs, the critical upper bound holds exactly when the signed discrepancy is supported on finitely many rays with pairwise irrational ratios of steps and satisfies the phase-sum identity in Theorem 2. For a ray of step $h$, the divisor sum of $k\,d(kh)$ over $k\mid n$ equals $2\sinh(nh/2)$ times an integral linear combination of $n$th powers of unit complex numbers. For each step $h$, some positive power of $\exp(h)$ is a reciprocal real quadratic unit or a Salem number. Equal spectra correspond to empty support. The criterion concerns existing surface pairs.

[Prior work](../../PRIOR-WORK.md#primitive-length-structure)

## Verification and reproduction

Both theorems have written proofs reviewed in separate AI sessions. The [Lean supplement](lean/README.md) proves local finiteness of the primitive class sets and length support. It also proves the sufficient direction of Theorem 2 under the exact ray hypotheses. The necessity direction, sharp lower bound and example remain written. The [Python check](critical_field.py) reproduces small prime tests, the discriminant calculation and finite checks of the local telescoping identity. The symbolic proof handles the full ranges. Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the arguments.
