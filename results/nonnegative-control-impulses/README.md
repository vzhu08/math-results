# Impulse counts and nonuniqueness in minimum-time nonnegative control

**Vincent Zhu** · Research direction · Version 2 · 28 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

Consider a real cyclic pair in dimension $n$ with one nonnegative scalar input, no state constraint, and endpoint impulses allowed. Let $T_M$ be the measure-control infimum and $T_U$ the bounded-density infimum.

If a measure is feasible at a positive finite time $T$ equal to either infimum, Theorem 1 bounds the union of the supports of all feasible measures for those endpoints by $\lfloor(n+1+\Omega T/\pi)/2\rfloor$, where $\Omega$ is the largest absolute imaginary part of an eigenvalue. For fixed $A$, the sharper bound is $WT/(2\pi)+C_A$. Here $W$ is the largest positive imaginary part whose real part is itself a real eigenvalue, or zero if none exists or the flow is periodic. For $W>0$, at every positive $T$ some transfer attains both infima and uses exactly $1+\lfloor WT/(2\pi)\rfloor$ sites in one optimizer. The count answers [Open Problem 4](https://cmc.deusto.eus/wp-content/uploads/2019/10/DiscHeat.pdf#page=21), under the stated feasibility hypothesis. [Lean common-support bound](lean/AstraLive/SupportProof.lean) · [Dated comparison](../../PRIOR-WORK.md#sharp-impulse-counts-in-nonnegative-control)

## Nonuniqueness of the minimum-time measure

Theorem 2 answers Open Problem 5 in the negative. For every $d\ge0$, one fixed stable normal system of dimension $3+2d$ has transfers between positive steady states, with one fixed target, for which $T_M=T_U=(2N+1)\pi$ and the minimizing measures form a polytope of dimension $N-2d$ for each integer $N\ge2d$. When $d\ge1$ the impulse rays can be pairwise distinct. In a three-dimensional example, the full adjoint zero set contains more points than a prescribed minimizer's support. That comparison concerns [Corollary 5.2.2 of the author manuscript](https://cmc.deusto.eus/wp-content/uploads/2019/10/DiscHeat.pdf#page=33). [Lean nonuniqueness theorem](lean/AstraLive/SteadyProof.lean) · [Dated comparison](../../PRIOR-WORK.md#nonuniqueness-in-minimum-time-nonnegative-control)

## Evidence and scope

The [Lean package](lean/README.md) verifies the explicit common support bound in Theorem 1 and the exact fixed-system nonuniqueness theorem, including the optimizer dimension and the two single-atom witnesses. The sharper fixed-system growth coefficient in Theorem 1, the matching lower construction, and the asymptotic classification have written proof status. The paper credits Voorhoeve's zero estimate via Zeng and the earlier control results of [Lohéac, Trélat and Zuazua](https://doi.org/10.1016/j.anihpc.2020.07.004). The general questions on feasibility and gaps between the two infima remain outside the scope.

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the argument.
