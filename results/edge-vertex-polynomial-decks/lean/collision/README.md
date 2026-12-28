# The triangle and claw exception

[GraphPolynomial.edgeVertexOnlyCollision](AstraLive/Solution.lean)

For finite simple graphs of the same positive order and with edges, the two independent polynomial decks agree while the original adjacency polynomials differ exactly for a triangle and a three-leaf star, padded with isolates. The proof includes existence for every order at least four.

Use Lean 4.36.0 and the pinned Mathlib revision in the manifest. Run `lake build Check` and `lake env lean Check.lean` to inspect the declaration and its axioms. The package is [Apache-2.0](LICENSE).

Vincent Zhu directed the research. OpenAI Codex developed and checked the formal proof.
