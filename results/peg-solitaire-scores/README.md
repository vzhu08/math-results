# Greedy scores for English peg solitaire

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#greedy-central-play-with-a-linear-score)

## Greedy central play

[Homework 22, question 7](https://sites.math.rutgers.edu/~zeilberg/math640_19.html) asks for a scoring function that leaves a single peg on the English cross board, preferably at the center. Starting with just the center vacant, a fixed integer weight per hole gives a unique highest-scoring successor at each of 31 jumps. The last peg is at the center. [Lean checks the full move sequence and strict comparisons](lean/README.md).

The [Maple caller](score.mpl) uses the separately published [course routine](https://sites.math.rutgers.edu/~zeilberg/EM19/C22.txt). Analyzing that routine requires binding its global EF and its function argument to the same score. The verification covers the mathematical model. Maple was not run.

## Symmetric degree-two bound

[Prior work](../../PRIOR-WORK.md#symmetric-degree-two-bound-for-peg-solitaire)

With square symmetry and arbitrary choices among maximizers, the minimum polynomial degree in the occupancy bits is two. Seven weights on single-hole orbits and eight weights on orbits of adjacent pairs suffice. For the lower bound, any invariant affine score assigns equal gains to all jumps of a fixed directed symmetry type. For every fixed priority order of the twelve types, at least one allowed play stops with two or more pegs. The case of a favorable tie rule remains open.

[Partial Lean verification](symmetry/README.md) checks all maximizing paths for the given quadratic score and an adverse stopping path for each real priority on zone triples. The dihedral orbit identification and reduction from affine scores are written.

## Verification

[Finite checks](check.py) reproduce all 196 strict comparisons for central play. For the quadratic score they enumerate all 226 distinct reachable positions and confirm that all 16 histories reach a central singleton. They also verify the obstruction for fixed priorities. Independent AI reviewers assessed the written arguments. Vincent Zhu directed the research. OpenAI Codex developed the scoring rules, checked and formalized the results within the stated scope, and prepared the manuscript.
