# Gaussian quadrature for Freud and logistic weights

**Vincent Zhu** · Research direction · Version 1 · 29 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

Theorem 1 gives sharp two-sided error orders for the ordinary full $n$-node Gaussian rule on the weighted Sobolev unit ball with fixed integer smoothness $r\ge1$. The norm includes every derivative through order $r$ in $L^p$ of the indicated measure. For the Freud density with $\beta>1$, the rate is $n^{-r(1-1/\beta)}$ for $1<p\le\infty$, and $n^{1/3-r(1-1/\beta)}$ for $p=1$. For the logistic density the rates are $(\log n)^{-r}$ and $n^{1/3}$, respectively. The results address [Suzuki's Questions 2 and 3](https://arxiv.org/pdf/2611.11545v1#page=18) for the ordinary Gaussian formula. [Dated comparison](../../PRIOR-WORK.md#ordinary-gaussian-rates-for-freud-and-logistic-weights)

## Exact bulk constants

For each fixed $1<p\le\infty$, Theorem 7 identifies the limiting error divided by the central spacing to the power $r$. The variational formula enforces the relation between the cell mean and the macroscopic last derivative. The paper evaluates the Hilbert case and proves the strict even-order correction for $p\ne2$. [Dated comparison](../../PRIOR-WORK.md#exact-bulk-constants-for-gaussian-quadrature)

## Exact endpoint constants

For $p=1$, Theorem 8 gives the exact limiting constants for both densities at their respective rates. The outer node gives the leading term. The logistic constant uses a weighted trace problem whose normalized trace constant at $r=1$ is $1/2$. [Dated comparison](../../PRIOR-WORK.md#exact-endpoint-constants-for-gaussian-quadrature)

All three results have reviewed written proofs. The scope is the ordinary full rule. Vincent Zhu directed the research. OpenAI Codex developed and checked the argument and prepared the paper.
