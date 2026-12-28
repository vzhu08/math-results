# Critical traces of a vibrating string

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

Consider the real Dirichlet wave equation on a string of length $L>0$ with a nonnegative potential that is essentially bounded on bounded time intervals. If the potential is additive in space and time, every real $H^{-1}$ observation of an energy solution either vanishes identically or takes both signs on every interval of length $2L$. This gives a sufficient condition for [Haraux's question in §4.3(1)](https://doi.org/10.4171/PM/1964).

There is a restricted converse. If the potential is additive on a time patch of length $R\ge 2L$ and the oscillation property at length $R$ holds for every solution and every linear combination of two interior point evaluations, then the potential is globally additive. On a half-line patch the lengths may depend on the solution and the observation. [Dated comparison](../../PRIOR-WORK.md#oscillation-and-additive-patch-rigidity-for-the-string)

## Closure at the critical time

For an additive potential, an invertible map from continuous traces on a $2L$ interval to continuous Cauchy data identifies the uniform closure by exact endpoint and invisible-mode orthogonality constraints. A mode is invisible when the observation annihilates it. For $m$ invisible modes, the signed annihilator has dimension $2m+2$ and the span of its positive part has dimension $2m+1$. Both are infinite if infinitely many modes are invisible. [Dated comparison](../../PRIOR-WORK.md#uniform-string-trace-closure-at-the-critical-time)

## Sharp approximation cost

With finitely many invisible modes, finite traces are dense on shorter intervals. Fix a uniform error tolerance $0<\varepsilon<1$ and remove a gap of length $\delta$ at the right of the critical interval $I$. The worst full-interval amplitude cost over unit-ball targets on the shortened interval is asymptotic as $\delta\downarrow0$ to $(1-\varepsilon)4^{2m}|\ell_{2m}|(I)\delta^{-(2m+1)}$, where $\ell_{2m}$ is the normalized endpoint annihilator defined in the paper. The estimate controls trace amplitude. [Dated comparison](../../PRIOR-WORK.md#sharp-amplitude-cost-for-string-traces)

## Evidence and scope

The paper gives written proofs of all three results, reviewed in separate AI sessions. Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the proofs.
