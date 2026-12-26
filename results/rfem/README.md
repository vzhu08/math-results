# Sharp mesh-grading dependence for recovered finite elements

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#mesh-grading-in-recovered-finite-elements) · [Verification](#verification)

## Result

Theorem 1 studies arithmetic nodal recovery from discontinuous affine functions to continuous quadratics for the homogeneous Dirichlet Poisson problem on shape-regular conforming triangles. The jump penalty is a strictly positive constant times the squared local edge size, including boundary edges.

With solution regularity H³, the energy error is second order on quasiuniform meshes in the largest diameter. The L² error is third order under the stated dual regularity. Under grading, the worst-case energy order in the largest diameter is exactly 3/2. The lower bound uses one fixed smooth compactly supported solution. The paper leaves sharpness of the graded L² estimate open.

## Proof and prior work

[Georgoulis and Pryer](https://arxiv.org/abs/1705.03649) introduced the method and observed the higher-degree rates numerically on uniform meshes. The proof uses a weighted flow to construct a recovery lift. A signed midpoint defect proves the graded lower bound. The weighted flow estimate and conditional Galerkin and obstruction steps are parts of the same article.

## Verification

This is a written proof supported by two independent Codex reviews. The separate Lean statements were typechecked with proof holes. OpenAI Codex developed the argument, reviewed it and prepared the manuscript and arithmetic checks under Vincent Zhu's research direction. Run the [mesh check](check.py) with Python for reproductions of the incidence, shape, flux and defect identities on two finite grids.
