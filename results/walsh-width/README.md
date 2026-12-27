# Necessary conditions for width-63 Walsh recovery

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#the-ordered-split-for-width-63-walsh-recovery)

## The ordered split

[Gao, Theorem 4.2 in version 2](https://hexagonmath.org/pdf/2612.08701v2) gives a width range of 63 to 64 for full-input exact Walsh recovery at dimension 64 with at least three fractional bits and one integer bit. In that model, an exact fit with total width at most 63 requires the ordered pair $(31,32)$ in Gao's two cuts. The written argument allows arbitrary signs in individual cells. Existence at width 63 remains open.

## Paired blocks and marked labels

[Prior work](../../PRIOR-WORK.md#paired-blocks-and-marked-labels-in-walsh-layouts)

One nonzero shift difference pairs the groups. Each row or column has two distinguished groups of size 16 on parallel affine four-flats. Each color distinguishes four parallel lines. The paper gives the possible block counts and necessary even-cardinality and xor conditions for marks produced by a parallel line.

## Solid block label count

[Prior work](../../PRIOR-WORK.md#solid-block-label-count-for-walsh-layouts)

For compatible solid four-by-four blocks with shifts and designated label sets fixed, at most a fraction $342225^{-128}$ of the $(16!)^{256}$ assignments can satisfy the necessary tests. The count uses the stated fixed data and imposes no extra conditioning on the remaining tests.

## Pooled crossing ceiling

[Prior work](../../PRIOR-WORK.md#pooled-crossing-ceiling-for-walsh-layouts)

Under the layout restrictions, pooling all 127 cells at a crossing before normalization and taking the two pair-sum quotients gives dimension at most 30, or at most 29 under the extra equal-difference hypothesis. These are upper bounds on this particular test.

## Projected support lemma

[Prior work](../../PRIOR-WORK.md#projected-support-for-triangular-witnesses)

[Lean verifies](lean/README.md) the abstract support inequality over an arbitrary field from the specified triangular witnesses and detecting coordinates.

## Polynomial specialization lemma

[Prior work](../../PRIOR-WORK.md#polynomial-column-specialization)

[Lean verifies](derivative/README.md) the derivative span inclusion at zero under independence after specialization and the polynomial relation with a nonzero common denominator.

## Verification

The two Lean packages cover the auxiliary statements at their explicit hypotheses. The Walsh rank and layout arguments are written. The [profile](check_profiles.py) and [layout](check_layout.py) checkers and the [crossing computation](crossings.py) reproduce finite parts of the analysis. Five independent AI reviews covered the written arguments. Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the mathematics and formalized the two lemmas.
