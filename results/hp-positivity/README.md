# The sharp nine-tenths mesh bound in one dimension

Vincent Zhu · Research direction · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Verification](#verification) · [Prior work](../../PRIOR-WORK.md#the-nine-tenths-mesh-bound)

How large can a single element be if the Galerkin solution must stay nonnegative everywhere, even between mesh nodes?

For the one-dimensional Poisson equation with zero Dirichlet data, **nine tenths of the interval** is the sharp uniform limit. The proposed proof of [Vejchodský and Šolín's Conjecture 6.2](https://users.math.cas.cz/~vejchod/preprints/dmp1D_strong.pdf#page=11) allows every choice of local polynomial degrees at least one, exact integrals and every almost everywhere nonnegative square-integrable load. A longer cubic boundary element can yield a negative solution even for an interval indicator.

Theorem 4 reduces the exact critical length at each degree to a one-variable polynomial maximum. It also bounds the deficit from one by $2/\sqrt{p-1}$ for $p\ge3$. We believe the arbitrary-degree proof and the one-variable reduction are new, with [moderate confidence](../../PRIOR-WORK.md#the-nine-tenths-mesh-bound).

Theorem 5 answers [Conjecture 1 for mixed boundary conditions](https://doi.org/10.4208/aamm.v1.n2.p201). With zero left value, nonpositive forcing and nonpositive right derivative, the solution is nonpositive on **every mesh**. Reflection puts each element in at most half the doubled interval. An affine term restores the prescribed derivative. We believe the arbitrary-degree conclusion is new.

## Verification

The proof is written. Two AI reviews supported the argument for the uniform bound. The second also examined the degree-dependent threshold. A further AI review supported the mixed-boundary argument. The work has not been peer reviewed.

* Run `python3 check.py` with Python 3.8 or later from this directory. The [integer checker](check.py) verifies the cubic factorization and certifies the other 40 degrees through 41 on 268 intervals. Higher degrees use an analytic estimate in Section 3.
* [AstraLive.bubble_transfer](AstraLive/Solution.lean) passed the Lean 4.36.0 Comparator. It assumes the nodal lower bound, integrability, the reciprocal mean and the integrand inequality. It proves the final integration and algebra step. In Lemma 3 take $a=xy$, $b=(1-x)(1-y)$, $W=1/(1-z)$ and $K=F_p(z)/(z(1-z))$. The finite element representation, spherical product formula and polynomial estimates remain outside Lean.
* To check the lemma in a Mathlib v4.36.0 project, run `lake env lean AstraLive/Solution.lean` from the directory containing the copied file. See the [verification guide](../../VERIFY.md) for evidence conventions.

Vincent Zhu directed the research. OpenAI Codex agents located the question, developed the argument, wrote the checker and formal lemma, prepared the paper and performed separate reviews.
