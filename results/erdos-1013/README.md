# Private colors in triangle-free graph extensions

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#private-colors-in-triangle-free-graph-extensions) · [Verification](#verification)

## Result

The paper gives a necessary condition for a particular way to raise the chromatic number of a minimum-order triangle-free graph. Add a disjoint auxiliary graph and pairwise nonadjacent shadow vertices. Each shadow has an independent neighborhood on each side, with no other added edges.

If both added vertex counts are small relative to the base order and the extension cannot be colored with $k$ colors, then outside an exceptional induced subgraph of chromatic number $o(k)$ every private-color assignment must use all but $o(\log k)$ of the other colors on incident shadows. The condition can be vacuous if some incident shadow has no available color. The proof gives a finite list lemma and a finite coloring-extension criterion. The ratio question in [Erdős 1013(ii)](https://www.erdosproblems.com/1013) remains open.

## Verification

The proof is written and uses published bounds for minimum order and list chromatic number. A separate Codex session reviewed the two finite arguments and the resulting asymptotic implication. Three exact Lean statements passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed the proof and prepared the manuscript.
