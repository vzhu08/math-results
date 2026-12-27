# Conditional real frame bound

[Lean source](AstraLive/Solution.lean) · [Paper](../paper.pdf)

CatalystHeight.frame_lower proves $A(B-H)^2\le 2H^3$ when $A>0$, $0\le H<B$, the three real frames have absolute determinant one and the specified shape, and all eight entries of the tensor difference lie in $[-H,H]$. The hypotheses are explicit in the declaration. The main theorem on integral catalysts is separate.

Run the pinned package with Lake. [Check.lean](Check.lean) shows the exact declaration and prints its axioms. The proof package uses [Apache-2.0](LICENSE).
