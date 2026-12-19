# Forty-four nodes for degree fifteen on the square

**Vincent Zhu** · Research direction · 19 December 2026

[Preprint](fifteen.pdf) · [LaTeX](fifteen.tex) · [Prior work](../../PRIOR-WORK.md#degree-fifteen-on-the-square) · [Lower certificate](lower.py) · [Construction](upper.py)

For uniform area on a square, a formula exact through total degree
fifteen and invariant under both sign changes and coordinate interchange
needs **44 distinct real nodes**. Signed weights and exterior nodes are
allowed. An eight-node orbit is called generic. Exactly one 44-node
rule has two generic orbits. It has one negative orbit mass and one
exterior orbit. Every positive rule of this degree needs at least three
generic orbits, at any node count. The positive closed-square minimum
remains open in this work.

## Proof and replay

The ordered squared coordinates retain information lost when passing
immediately to symmetric invariants. Weighting the cubic moment matrix
by the first squared coordinate gives a square evaluation matrix at
40 or 41 nodes. Two different generic orbits would then be orthogonal
in a kernel determined by the uniform moments. A monic degree-18
eliminant reduces this to a rational resultant. Its residue is 705
modulo 1009. The calculation reduces a rational number with invertible
denominator, so no integrality of unknown nodes is required.

For attainment, three Gaussian steps of sizes two, three and four
determine the generic, axis and diagonal data. The axis Hankel matrix
has negative determinant. Interchanging the two special orbit counts
forces a quartic of negative discriminant. These tests concern only
the two-generic case.

Run in this directory with Python 3.12, SymPy 1.14 and assertions enabled.

```sh
python -B lower.py
python -B upper.py
```

The first script interpolates a norm at 307 field elements. The second
uses rational polynomial remainders to check all twenty invariant
moments, the root brackets, signs of leading minors and the alternate
discriminant. A separate AI reviewer reproduced the
construction and discriminant checks and inspected the lower-bound
code. The lead replayed the resultant. The proof is computer-assisted and written. No Lean
verification or peer review is claimed.

## Comparison on 19 December 2026

[Zaidi, version 1](https://doi.org/10.20944/preprints202612.0607.v1),
Section 11, Table 15 and Conclusions, reports 40 as the lower bound
and a known 44-node rule. [Omelyan and Solovyan](https://doi.org/10.1016/j.cam.2005.04.005),
Tables 1 and 7, report the earlier negative-weight exterior rule.
Their positive 44-node constructions use rotational symmetry. The
paper here gives a direct construction without identifying it with
a particular table entry. We believe the unconditional lower bound
under full symmetry is new, with moderate confidence. We make no
priority claim for existence at 44.

Vincent Zhu directed the research. OpenAI Codex agents identified
the question, developed the proof, checked the arithmetic and wrote
the article and supporting scripts.
