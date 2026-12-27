# Triangular coefficient extraction

[Amrr.straightening](AstraLive/Solution.lean) equates two finite coefficient extractions over the rationals. It allows arbitrary rational polynomials $p,w$, separate rational constants $c_j$, an alternating polynomial, and an offset $s$ below the spacing $d$. The target exponents are $s+dj$ with zero-based $j$.

This is the general polynomial reduction in Theorem 2 of the [paper](../paper.pdf). The deformation, interpolation and evaluation of the corrected product appear in the written proof.

[Check.lean](Check.lean) shows the declaration and prints its axioms. The pinned Lake project is licensed under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex formalized and checked the proof.
