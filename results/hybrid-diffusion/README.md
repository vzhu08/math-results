# A hybrid diffusion scheme on arbitrary polyhedral meshes

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#hybrid-diffusion-network) · [Exact examples](check.py) · [Two-edge identity](Star.lean)

Vincent Zhu directed the research. OpenAI Codex agents sourced the question, developed the construction and proofs, wrote the checker and formal lemma, and reviewed the argument.

## What the construction gives

For a bounded Lipschitz polyhedral domain in any dimension at least two, the input is a finite polyhedral mesh, arbitrary interior cell points and a measurable symmetric tensor between two fixed positive multiples of the identity. A fine auxiliary lattice has nonnegative conductances in finitely many directions. Cell unknowns couple to lattice points within their cells. Currents crossing the original faces give conservative fluxes. Eliminating the auxiliary unknowns preserves the original integrated cell loads and gives symmetric nonnegative transmissibilities with Dirichlet grounding. The reduced energy has uniform Poincaré and strong L² compactness. The scheme converges to the weak Dirichlet solution and satisfies a discrete maximum principle.

This is a written answer to the hybrid version of [Droniou's closing question](https://arxiv.org/pdf/1407.1567#page=37), equation (7.1). Section 1.1 permits additional unknowns. The smooth face estimate in Remark 1.3 uses exact samples at all unknowns. Equation (1.12) is introduced for the cell-only case on pages 5–6. In the construction, the face pairing controls the reduced energy once the auxiliary equations hold. On arbitrary vectors the full energy also contains the residual pairing derived in Section 4. We do not claim a face-order estimate from eliminated cell samples alone, a local reduced stencil, a bound on auxiliary cost or linearity of the optional clipping procedure for rough continuum traces. Linearity is for prescribed discrete boundary values.

## Prior work on 19 December 2026

We believe the combination of conservative balance on the original cells, symmetric nonnegative elimination and compactness on arbitrary partitions is new, with moderate confidence. [Su and Wu (2024)](https://doi.org/10.1016/j.apnum.2024.01.008) already obtained symmetry, coercivity and a discrete maximum principle with a nonlinear vertex-centered correction on star-shaped polygons. Their (H2) assumes a uniform lower bound on cell area relative to the square of the mesh size and a uniform bound on the number of sides. Here the system for prescribed boundary samples is linear, retains the original cell loads and imposes neither restriction. The auxiliary grid may be expensive and elimination may give a dense matrix.

The individual directional and elimination techniques are established. [Fehrenbach and Mirebeau](https://arxiv.org/abs/1301.3925) and [Ngo and Huang](https://arxiv.org/abs/1503.08177) treat structured grids. [Le Potier](https://www.numdam.org/item/CRMATH_2009__347_1-2_105_0/) uses generalized finite differences. [Chernyshenko and Vassilevski](https://dodo.inm.ras.ru/vassilevski/wp-content/uploads/Chern-Vass-FVCA7.pdf) and [interpolation-based schemes](https://www.sciencedirect.com/science/article/pii/S0021999114004914) use solution-dependent coefficients. These comparisons do not establish priority.

## Checks and limits

Run `python3 check.py` with Python 3.8 or newer. The six rational tests use a unit square, tensor with diagonal two and off-diagonal one, and the function twice the first coordinate minus the second. The exact flux through each split is −3. Every reduced two-cell matrix has strictly negative symmetric off-diagonal entries and positive row sums. Each diagonal split includes a boundary-only segment. The examples test the network algebra and face orientation. They do not prove convergence.

The Lean 4.36.0 Comparator verified `AstraLive.star_pair` in [Star.lean](Star.lean). In a Mathlib v4.36.0 project run `lake env lean Star.lean`. This covers the sign and energy identity for eliminating a vertex with two incident edges. The general elimination, geometry, estimates and convergence are written proofs. A separate AI review supported the construction under the stated hybrid interpretation and flagged the difference between the full and reduced forms. The work has not been peer reviewed.
