# Norm convergence and endpoint recovery for de Branges Hermite series

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

Let $E=A-iB$ be Hermite–Biehler with $E'/E$ bounded in the upper half-plane. Let $T$ be the real zeros of $B$ and let $m\ge1$ be the multiplicity. The Hermite blocks are $B^m$ times the principal parts of $F/B^m$ at the nodes.

For $1<p<\infty$, the normalized derivatives through order $m-1$ define a bounded sampling map from $H^p(E^m)$ into $\ell^p$. The map is onto exactly when the phase derivative has a positive lower bound on $T$. Under that bound the original series converges unconditionally in norm and locally uniformly. The only reconstruction defect is when $T$ is finite and the Herglotz linear coefficient of $-A/B$ is positive. In that case the kernel consists of $B^mP$ with $\deg P<m-1/p$. The finite correction also gives recovery at $p=1$.

The norm theorem answers the question immediately before [Theorem 15 of Gonçalves and Littmann, arXiv v2](https://arxiv.org/pdf/1510.08383v2#page=21). The example $E(z)=(z+i)^2$ exhibits the defect in the literal finite-node reconstruction statement in that version. [Dated comparison](../../PRIOR-WORK.md#norm-convergence-of-de-branges-hermite-series)

## The endpoint with infinitely many nodes

At $p=1$, for infinite $T$ with the same positive node slope bound, the raw series converges locally uniformly and, after division by $E^m$, in weak $L^1$. For some inputs, every sufficiently large symmetric truncation has infinite norm. The exact trace criterion applies the real Hardy test to the simple residues spread over small intervals around the nodes. A logarithmic cutoff with one anchor correction yields uniformly bounded finite-rank operators that recover every input in norm. [Dated comparison](../../PRIOR-WORK.md#the-de-branges-hermite-endpoint)

## Evidence and scope

Both results have written proofs reviewed in separate AI sessions. The comparison to the reconstruction statement is for the arXiv v2 text. The paper credits the Hilbert-space and multiplicity-two precedents, the lattice Hardy trace, and related Clark-space results.

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the argument.
