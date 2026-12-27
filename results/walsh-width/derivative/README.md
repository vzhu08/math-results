# Span inclusion after polynomial specialization

[WalshWidth.specialized_derivative](AstraLive/Solution.lean) works over any field. Let the polynomial column $g$ vanish at zero, and suppose $qg=\sum_i p_i B_i$ for a nonzero polynomial $q$, with the specialized columns $B_i(0)$ independent. The declaration proves that $g'(0)$ belongs to the span of those specialized columns.

The rank conditions and reduction that produce the polynomial relation in the Walsh application are outside this declaration.

[Check.lean](Check.lean) shows the exact declaration and prints its axioms. Use the pinned Lake environment. The standalone Lean package is licensed under [Apache-2.0](LICENSE).
