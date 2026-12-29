# A five-cell Euler entropy counterexample

**Vincent Zhu** · Research direction · Version 1 · 29 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

Five periodic cells refute [Aguillon et al., Conjecture 1](https://doi.org/10.1051/m2an/2023098) for the Euler system with $\gamma=2$, CFL $0.1$, and ordinary componentwise minmod of the specified entropy coordinates. Under the appendix equal-step rule and the explicit capped CFL choices in the paper, the total mathematical entropy increases by more than $8\times10^{-12}$. Summing the proposed cell inequalities over the periodic grid cancels the shared numerical fluxes. [Dated comparison](../../PRIOR-WORK.md#five-periodic-cells-for-the-euler-entropy-conjecture)

The [Lean package](lean/README.md) verifies the finite reduced recursion, positivity and the squared-speed conditions at both stages, total mass equality, and the strict entropy increase. The reduction from the published HLL method, the time-step convention and the periodic telescoping argument have reviewed written proofs. The result uses the stated time rule and gives no conclusion for arbitrary shortened steps.

Vincent Zhu directed the research. OpenAI Codex developed and checked the proof with separate AI review.
