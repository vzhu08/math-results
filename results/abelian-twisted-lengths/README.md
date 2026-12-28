# Nonisometric closed hyperbolic three-manifolds with identical abelian twists

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](twisted.pdf) · [LaTeX](twisted.tex) · [Source ZIP](twisted-source.zip)

Does agreement of all abelian twists of the geodesic $L$-series determine a closed negatively curved manifold up to isometry? The first open problem after Remark 12.2.5 of Cornelissen and Peyerimhoff's chapter asks this question. The paper gives a negative answer in dimension three. [Published chapter](https://doi.org/10.1007/978-3-031-27704-7_12) · [Earlier version, p. 46](https://arxiv.org/pdf/2107.00253v1#page=46)

Theorem 1 constructs pairs of closed, connected, oriented three-manifolds whose sectional curvatures are arbitrarily close to $-1$. There is no isometry in either orientation. For arbitrarily large integers $p$, their integral first homology groups are identified with $\mathbb{Z}/p\mathbb{Z}\times\mathbb{Z}/2\mathbb{Z}$. In every class under that one identification, the entire multiset of primitive oriented geodesic lengths agrees.

## Constant curvature

Theorem 6 gives pairs with the same properties and constant curvature $-1$.

[Dated comparison](../../PRIOR-WORK.md#abelian-twists-at-constant-curvature)

## Every prescribed positive first Betti number

Theorem 8 gives closed hyperbolic pairs for every integer first Betti number $r\ge1$. The identified first homology is $\mathbb{Z}^r\times\mathbb{Z}/p\mathbb{Z}\times\mathbb{Z}/2\mathbb{Z}$ for arbitrarily large $p$. The classwise length equality implies equality of the geodesic $L$-series for all complex characters, including nonunitary ones, on right half-planes that may depend on the character.

[Dated comparison](../../PRIOR-WORK.md#abelian-twists-at-positive-first-betti-number)

## Evidence and prior work

The three theorems have written proofs reviewed in separate AI sessions. The finite checks cover both seven-sheeted actions, signed cycle data, two determinants and the integral surgery matrices for the positive-rank construction. To reproduce them, run the two Python files in the same directory with `python -B twisted_check.py` and `python -B rank_check.py`. The geometry has written proof status. The question for higher-dimensional unitary representations remains open in this paper. [Finite checks](twisted_check.py) · [Surgery matrix checks](rank_check.py) · [Dated comparison](../../PRIOR-WORK.md#abelian-twisted-geodesic-lengths)

Vincent Zhu directed the research. OpenAI Codex selected the question, developed and checked the constructions, and wrote the article.
