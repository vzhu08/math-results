# A projected support bound for triangular witnesses

[WalshWidth.projected_support](AstraLive/Solution.lean) gives a support-size bound over an arbitrary field. The declaration assumes pointwise separation of the indexed permutations, that vanishing on $D$ implies vanishing outside $A$, and triangular witnesses for the prescribed pivots. It verifies $\sum_i\max(|A|,|S_i|)\le n(|A|+|D|)$. The statement retains the reviewed disjointness assumption on $A$ and $D$.

The verification covers the abstract projection lemma. Walsh rank, the width split, the layout and classification arguments lie outside this declaration.

[Check.lean](Check.lean) shows the exact declaration and prints its axioms. Use the pinned Lake environment. The standalone Lean package is licensed under [Apache-2.0](LICENSE).
