# Natural density and first exclusions for delayed congruences

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#prime-tail-natural-density-for-delayed-congruences)

## Natural density under a prime-tail condition

Choose one residue class for each modulus $q$, and count its hits only from $q$ onward. Let $\tau_y$ be the additional Haar measure covered by moduli with a prime factor greater than $y$, after excluding coverage already provided by the $y$-smooth moduli. A growth condition on the accumulated tail decay implies that the deleted set has natural density equal to the Haar measure of the full union. In particular, it is enough that $\tau_y \le \exp(-c(\log y)^2/\log\log y)$ eventually for some $c>1/2$. The general logarithmic density question in [Erdős problem 25](https://www.erdosproblems.com/25) remains open here.

## Capped harmonic first exclusions

[Prior work](../../PRIOR-WORK.md#capped-harmonic-first-exclusions)

When $\sum_{j\ge1}2^{-j}\log(1/\tau_{\exp(2^j)})$ diverges, cap the harmonic mass of hits first assigned to each modulus $q$ at $B/q$, for any fixed $B>0$. The total capped mass divided by the harmonic sum through the cutoff tends to zero. This estimate leaves the excess above the cap outside its scope.

## Finite weighted cut inequality

[Prior work](../../PRIOR-WORK.md#finite-weighted-cut-for-delayed-residue-classes)

[Lean verifies](lean/README.md) the finite grouping and Cauchy–Schwarz inequality from the stated nonnegativity, label and cut budgets. The arithmetic estimates that supply those budgets and both analytic theorems are written.

Two independent AI reviewers assessed the written arguments. Vincent Zhu directed the research. OpenAI Codex developed, checked, formalized and wrote the results within the scopes above.
