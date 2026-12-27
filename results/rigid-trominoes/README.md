# Locking thirteen L-trominoes in an eight-by-eight tray

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

An exact census gives 58,833 colorable square-symmetry orbits and 631 distinct hole profiles. The paper gives the precise hypotheses and the written argument.

## Census

There are 470060 individually blocked 13-tile placements and 58891 D4 orbits. Every such contact cone is zero. Exactly 469596 placements or 58833 orbits admit the stock-bounded coloring. Among these 267 orbits have size four and 58566 size eight, with 631 different area partitions of the empty cells.

Closed 8 by 8 tray. Each tile is a grid-aligned 2 by 2 square missing one unit cell. Distinct interiors. Side-adjacency coloring from three colors, at most seven of each. Simultaneous planar motion allowed after the initial placement.

[Prior work](../../PRIOR-WORK.md#rigid-trominoes-census)

## Fifty

Fifty 13-tile packings in the 8 by 8 tray have a legal three-coloring, distinct radial moments, 25 empty cells and trivial endpoint contact cone.

Unit L-trominoes on the grid, at most seven of each color, side contact requires different colors. Moment sums squared doubled distances of occupied cell centers from the tray center.

[Prior work](../../PRIOR-WORK.md#rigid-trominoes-fifty)

## Isolation

For a finite collection of grid cell bodies with some pinned, a trivial cone of endpoint normal velocities implies that every sufficiently near feasible planar pose is the identity.

Each body is a finite set of integer unit cells. Distinct bodies have nonoverlapping open cells in a feasible pose. Translations and orientation-preserving rotations are independent. Pinned bodies stay fixed.

[Prior work](../../PRIOR-WORK.md#rigid-trominoes-isolation)

[Checked Lean lemma](lean/isolation/README.md).

## Reproduction and verification

[classify.cpp](classify.cpp), [cone.hpp](cone.hpp), [enumerate.cpp](enumerate.cpp), [paths.py](paths.py).

Run paths.py with Python 3 and assertions enabled. Compile enumerate.cpp and classify.cpp with C++20 and optimization. Stream the enumerator output to the classifier. The census and the fifty examples are checked computationally. Lean checks the sufficient isolation criterion.

## Attribution and prior work

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the arguments and formalized the linked lemmas. The 25 Holes Challenge supplies the tray model. The written proof and exhaustive computation connect axial blocking with local isolation in this tray, using a sufficient endpoint contact criterion. [Original source](https://gamepuzzles.com/25holes.htm).
