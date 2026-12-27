# Clique restrictions in a smallest non-seven-colorable 2-planar graph

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip)

[Zhang's question](https://mathoverflow.net/questions/346655) asks about the chromatic number of 2-planar graphs. These are structural partial results. Whether every 2-planar graph is seven-colorable remains open here.

## Seven-clique separation

In a finite simple 2-planar graph, every seven-clique contains two vertices for which no component outside the clique has neighbors at both. The result uses the two drawing classes reported by Angelini, Bekos, Kaufmann and Schneck. Consequently a smallest non-seven-colorable 2-planar graph has no seven-clique. [Prior work](../../PRIOR-WORK.md#seven-clique-separation-in-two-planar-graphs)

## Crossing-corner triangles and one prism drawing

In a good drawing of a smallest non-seven-colorable 2-planar graph, the disk bounded by an edge and two rays meeting at a crossing has no original vertices on the side opposite both continuations. This rules out a six-clique drawn with internal crossings exactly the crossed pairs of the triangular-prism diagonals. [Prior work](../../PRIOR-WORK.md#crossing-corner-triangles-in-two-planar-graphs)

## Verification

The [rotation checker](verify.py) checks both seven-clique representatives, and the [case checker](cut_check.py) verifies the finite boundary choices and equality patterns used in the second argument. Independent AI reviewers examined the written arguments. Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the work.
