# Signed Dirac spectrum rigidity for round spin lens spaces

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](lens.pdf) · [LaTeX](lens.tex) · [Source ZIP](lens-source.zip)

Let two three-dimensional round spin lens spaces have the same Dirac spectrum, with multiplicities, after multiplying one spectrum by $\varepsilon\in \{-1,1\}$. There is a spin isometry with orientation sign $\varepsilon$. The theorem covers all orders and both spin structures when the order is even.

This proves [Boldt, Conjecture 4.12](https://arxiv.org/pdf/1504.03121v2#page=13). The proof uses the established spin-isometry classification and generating functions for the Dirac multiplicities. A character calculation recovers the labels needed for the spin-isometry congruences, with separate treatment of exceptional reduced orders.

## Evidence and prior work

The [Lean proof](lean/README.md) verifies the full generating-function implication at all orders and for both signs, using a separate elementary argument. The correspondence between those functions and the geometric Dirac spectra, and between the parameter congruences and spin isometries, uses the published results cited in the paper.

The paper gives the written geometric argument. The [finite checks](lens_check.py) reproduce the signed multiplicity tests through order 55 and compare the projected invariants through order 900. The result concerns the signed Dirac spectrum for the round metric in dimension three. [Dated comparison](../../PRIOR-WORK.md#signed-dirac-rigidity-for-round-spin-lens-spaces)

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the argument.
