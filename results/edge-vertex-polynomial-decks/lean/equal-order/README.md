# Equal edge and vertex counts

[GraphPolynomial.edgeVertexEqualOrder](AstraLive/Solution.lean)

For finite simple graphs with a common positive number of vertices and with as many edges as vertices, the two independent multisets of edge deletion and padded endpoint deletion adjacency characteristic polynomials determine the adjacency characteristic polynomial.

Use Lean 4.36.0 and the pinned Mathlib revision in the manifest. Run `lake build Check` and `lake env lean Check.lean` to inspect the declaration and its axioms. The package is [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proof.
