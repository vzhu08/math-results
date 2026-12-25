# Global approximation of joint diagonalization by complex similarity

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#joint-diagonalization-by-similarity) · [Verification](#verification)

## Results

For two complex matrices, take the sum of their off-diagonal Frobenius norms after a common invertible change of basis. Theorem 1 gives a finite exact-arithmetic procedure to find a change of basis within any prescribed positive additive tolerance of the infimum. For algebraic coordinates and tolerance, it gives a Turing algorithm. The procedure uses finite grids and a real polynomial sign test, and also applies when the infimum is unattained.

Theorem 2 proves attainment for irreducible pairs. It bounds the inverse of normalized changes of basis on a sublevel by using a spanning family of matrix words. This gives one explicit sufficient grid for each tolerance. The grid has up to $(2N+1)^{2n^2}$ points and may be expensive.

## Proof and prior work

The paper credits [F. Graeber's nonattainment example](https://github.com/lefttosolve2/open-math-agents/pull/171879) for the [original MathOverflow question](https://mathoverflow.net/q/315215). The argument uses standard real quantifier elimination and Burnside's theorem. The [dated comparison](../../PRIOR-WORK.md#joint-diagonalization-by-similarity) distinguishes this objective from fitting a nearby jointly diagonalizable tuple and from iterative real-input methods.

## Verification

This is a written proof. Independent Codex review supported both theorems and the two-by-two example. OpenAI Codex developed the arguments and draft under Vincent Zhu's research direction. The result has no Lean proof and makes no claim of a practical speedup or priority.
