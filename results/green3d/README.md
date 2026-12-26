# Negative discrete Green values on three-dimensional Delaunay meshes

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#negative-discrete-green-values-in-three-dimensions) · [Verification](#verification)

## Result

For the continuous piecewise affine Dirichlet Green function of the Laplacian, the paper constructs strictly Delaunay, uniformly shape-regular and quasiuniform tetrahedral families with a negative value at an interior neighbor of the fixed pole. At the mesh scale $H$ the negative value satisfies $H G(Y)<-5$ and the vertex $Y$ approaches the pole as the mesh is refined.

One family uses a fixed sheared box and every scale of the form $H=1/(2n+1)$ for integers $n\ge1$. The other uses inscribed polyhedral approximations of the unit ball for every $0<H<1/100$, with all boundary vertices on the sphere and each computational domain containing the ball of radius $1-H^2$. The proof does not require nesting and gives no conclusion at a fixed second point.

## Verification

This is a written proof. The [mesh check](mesh.py) verifies the exact local geometry and stiffness identities, including 552 strict comparisons. The [example check](example.py) uses independent exact elimination on the 200-tetrahedron example. Keep the two scripts together and run each with standard Python. The written argument proves persistence at all specified scales. Four exact Lean statements passed elaboration.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the argument, prepared the manuscript and implemented the checks. A separate Codex session reviewed the written proof.
