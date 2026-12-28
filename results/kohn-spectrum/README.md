# The positive Kohn spectrum of standard sphere quotients

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](kohn.pdf) · [LaTeX](kohn.tex) · [Source ZIP](kohn-source.zip)

For a standard three-dimensional CR lens space, the positive Kohn-Laplacian multiplicities on functions determine the group order and normalized slope up to inversion. This answers Fan, Kim, Plzak, Shors, Sottile and Zeytuncu's question and Gutiérrez, Lauret and Rossetti's Problem 5.3 at every order. [Fan et al.](https://arxiv.org/pdf/2206.14250v1) · [Gutiérrez, Lauret and Rossetti](https://arxiv.org/pdf/2312.15214v1#page=12) · [Dated comparison](../../PRIOR-WORK.md#all-orders-kohn-rigidity-for-cr-lens-spaces)

## Finite free unitary actions in complex dimension two

The positive Kohn spectrum for the standard quotient of the three-sphere determines a finite freely acting subgroup of $U(2)$ up to unitary conjugacy. The all-orders cyclic classification is the shared advance. Earlier nonabelian recognition and uniqueness are credited to [Cohen et al.](https://arxiv.org/pdf/2509.11463v1#page=4). [Dated comparison](../../PRIOR-WORK.md#kohn-rigidity-for-free-unitary-actions-on-the-three-sphere)

## Equal-order divisor inversion

A symmetric finite sum of terms $C a^i b^j A^a B^b$ on nonnegative integer pairs is determined by its ordered positive factorization sums if each root-of-unity pair $A,B$ has equal order. The paper also gives finite tests for bounded polynomial degree and period. [Dated comparison](../../PRIOR-WORK.md#equal-order-divisor-inversion)

## The bidegree obstruction

For complex dimension $n\ge2$, an alternating-diagonal identity characterizes positive Kohn isospectrality. Any difference in the frequency data at exact order $N$ must have $2(n-1)\operatorname{rad}(2(n-1))\mid N$. Within a Kohn-isospectral pair, equality of bidegree dimensions is equivalent to equality of holomorphic dimensions and to equality of the round function spectra. [Dated comparison](../../PRIOR-WORK.md#the-kohn-bidegree-obstruction)

## Bidegree rigidity in real dimension five

For finite free subgroups of $U(3)$, equality of the positive Kohn spectra on the standard five-sphere quotients forces equality of every invariant harmonic bidegree dimension. This answers the dimension-five case of Gutiérrez, Lauret and Rossetti's Question 2.11. The previously known inequivalent examples with identical bidegrees remain compatible with this result. The theorem concerns bidegree dimensions. The unrestricted case in complex dimension at least four remains open. [Dated comparison](../../PRIOR-WORK.md#bidegree-rigidity-on-five-sphere-quotients)

## Finite determination with unknown order and dimension

For each positive multiplicity sequence of a standard finite free unitary sphere quotient in complex dimension at least two, a finite initial segment, including zeros at missing indices, determines the whole sequence within this class. The recovery terminates without knowing the group order or dimension in advance. The paper gives no practical complexity bound. [Dated comparison](../../PRIOR-WORK.md#finite-determination-of-positive-kohn-multiplicities)

## Evidence and scope

The paper gives six written results. The [Lean package](lean/README.md) verifies the all-orders cyclic congruence model, the infinite-test divisor inversion theorem, and the higher-dimensional bidegree criterion and obstruction in its weighted formula model. The harmonic dictionary from geometry to those formulas is cited. The finite divisor tests, classification for arbitrary free unitary groups, finite determination and real-dimension-five theorem have written proof status.

Three finite checks accompany the paper. [Divisor and lens checks](kohn_check.py) · [Finite determination check](kohn_limit_check.py) · [Five-dimensional bidegree check](kohn_five_check.py)

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the arguments and formalized the three stated formula results. The formalization work contributed the shorter finite-difference proof of divisor inversion.
