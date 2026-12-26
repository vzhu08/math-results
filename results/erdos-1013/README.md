# Private colors in triangle-free graph extensions

**Vincent Zhu** · Research direction · Version 2 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#private-colors-in-triangle-free-graph-extensions) · [Verification](#verification)

## Result

The paper gives a necessary condition for a particular way to raise the chromatic number of a minimum-order triangle-free graph. Add a disjoint auxiliary graph and pairwise nonadjacent shadow vertices. Each shadow has an independent neighborhood on each side, with no other added edges.

If both added vertex counts are small relative to the base order and the extension cannot be colored with $k$ colors, then outside an exceptional induced subgraph of chromatic number $o(k)$ every private-color assignment must use all but $o(\log k)$ of the other colors on incident shadows. The condition can be vacuous if some incident shadow has no available color. The proof gives a finite list lemma and a finite coloring-extension criterion. The ratio question in [Erdős 1013(ii)](https://www.erdosproblems.com/1013) remains open.

## Direct edges and independent pairs

The second version adds a finite simultaneous-occupancy lemma and a direct-edge application. Let a triangle-free graph be formed by adding arbitrary cross edges to disjoint minimum-order triangle-free graphs of chromatic numbers $k$ and $r$. Theorem 4 uses the published estimates $h_3(q)=\Theta(q^2\log q)$ and the triangle-free maximum-degree coloring bound $O(d/\log d)$. Uniformly for $k\ge r$ sufficiently large and integers $L\ge1$ with $Lr^2\le k^2$, it gives jointly independent sets $A,B$ on the two sides with $\min(|A|,L|B|)\ge\lfloor c\sqrt L\,r\log r\rfloor$ for one constant $c>0$. The balanced application takes $L=1$.

The result rules out the stated criterion based only on hitting all pairs of given sizes. It gives one independent pair. A simultaneous choice of all color classes and the original ratio remain open.

## Verification

The paper is a written proof using published order, list-chromatic and maximum-degree bounds. Separate Codex sessions reviewed the shadow and direct-edge arguments and their finite lemmas. The direct-edge Lean statements passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed the proof and prepared the manuscript.
