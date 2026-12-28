# Simultaneous zeros beyond power-law Fourier sampling

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

Let $S$ be continuous, strictly increasing and unbounded on $[0,\infty)$, with $S(0)=0$ and inverse $h$. Assume that for every $0<d<1$, $S(dh(R))=O_d(R^{\tau(d)})$ for some $\tau(d)\in(0,1)$. Take strictly increasing real sequences $\Lambda=(\lambda_j)$ and $M=(\mu_j)$, indexed by $\mathbb{Z}$ and tending to the respective infinities at their two ends. Suppose that
$$
\liminf_{|j|\to\infty}h(|\lambda_j|)(\lambda_{j+1}-\lambda_j)>\tfrac12,\qquad
\liminf_{|j|\to\infty}S(|\mu_j|)(\mu_{j+1}-\mu_j)>0.
$$

The complex Schwartz functions that vanish on $\Lambda$ and have Fourier transforms that vanish on $M$ form an infinite-dimensional space. This includes $S(t)=\exp(t^a)-1$ for every $a>0$. The strict half-gap hypothesis remains in force. The paper leaves the boundary and the smaller weighted space $H(S)$ open.

## Evidence and prior work

The theorem has a written proof reviewed in separate AI sessions. The [Lean supplement](lean/README.md) verifies the full stated theorem under the strict two-tail scale and gap hypotheses. It does not establish the boundary case, the weighted-space assertion or a separate verification of the examples. [Lysen, §4.2](https://arxiv.org/pdf/2509.17600v2#page=10) supplies the motivating asymmetric setting. The result extends the nonuniqueness regime to the fast scales above. See the [dated comparison](../../PRIOR-WORK.md#fast-asymmetric-fourier-zeros).

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the argument.
