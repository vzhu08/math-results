# Exactly 36 nodes for degree thirteen on the square

**Vincent Zhu** · Research direction · 19 December 2026 · Version 1

[Preprint](square.pdf) · [LaTeX source](square.tex) · [Prior work](../../PRIOR-WORK.md#degree-thirteen-on-the-square) · [All results](../README.md)

## Result

A fully symmetric cubature rule exact through degree 13 for uniform area
on the square needs **at least 36 distinct real nodes**, even with signed
weights or nodes outside the square. A 36-node rule exists with positive
weights. Two of its orbits are outside the square.

Full symmetry means invariance of the weighted nodes under both sign
changes and coordinate interchange. This distinction matters for formulas
with only reflection symmetry. The [positive-weight companion](positive.md)
proves that requiring positive weights and keeping all nodes in the
closed square raises the minimum to 37. One such rule has all
its nodes in the open square.

[Companion preprint](positive.pdf) · [LaTeX source](positive.tex)

[Zaidi, Proposition 9.2, Table 11 and Conclusions](https://www.preprints.org/manuscript/202612.0607)
gave a verified 36-node construction and a conditional minimum. We believe
the unconditional lower bound and the reduction to the two small quotient
algebras are new. See the [dated comparison](../../PRIOR-WORK.md#degree-thirteen-on-the-square).

## How the lower bound works

Weighted moment matrices leave three orbit patterns with 32 or 33 nodes.
For three generic orbits the inverse moment matrix forces three
orthogonality equations. For two generic orbits the two evaluations lie
on a line through a prescribed weighted mean. Two smaller moment matrices
give two quadratic equations. A rank bound on the remaining matrix gives
one more equation. In each case multiplication by the last polynomial
is invertible modulo the first two over the rationals. The quotient
dimensions are only nine and four.

## Verification

The [written proof](square.pdf) includes the moment reduction and the
attainment certificate. Run the following in this directory using Python
3.10 or later with SymPy 1.14 for the first check.

```sh
python -B lower.py
python -B upper.py
```

- [Lower bound](lower.py) reconstructs all six polynomials from the
  moments, checks determinants 6 and 16 modulo 17 after rational reduction,
  and verifies two polynomial identities over the rationals.
- [Upper bound](upper.py) uses only rational arithmetic and the standard
  library. It checks the contraction bounds and orbit inequalities at the
  center in Table 1 of the paper.
- [Lean proof](AstraLive/Solution.lean) proves both `no_common_zero`
  statements by integer polynomial identities over the reals. They were
  checked by the pinned Comparator with Lean 4.36.0 and Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The reduction from
  cubature to those equations and the contraction argument are outside
  these formal statements. In a matching Mathlib project run
  `lake env lean AstraLive/Solution.lean`.

Vincent Zhu directed the research. OpenAI Codex agents developed the
reductions, constructed the certificates and prepared the proof, article
and code. Separate AI reviews checked the lower and upper arguments.
These reviews do not constitute peer review.
