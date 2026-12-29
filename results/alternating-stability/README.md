# Stability of perturbed projections with unbounded intersection

**Vincent Zhu** · Research direction · Version 1 · 29 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip) · [Exact arithmetic checks](check_bounds.py)

Let a finite family of nonempty closed convex sets in a real Hilbert space have unbounded common intersection $E$. Fix any start and any order that visits each set infinitely often. Under all Attouch–Wets perturbations of the visited sets, convergence in distance to $E$ is equivalent to norm convergence into $E$ and to nonempty interior of $E$. If the interior is empty, one index chosen before the order suffices to break distance convergence. For any prescribed infinite subset of its visits, changes can be confined to that subset. The result gives a written answer to the fair-order question in §4 of [Battistoni et al.](https://doi.org/10.1007/s10107-026-02374-w). [Dated comparison](../../PRIOR-WORK.md#stability-for-fair-projection-orders)

## Stable projections without global regularity

A cone and a halfspace in three dimensions give a stable pair with unbounded, intersecting solution sets and no global regularity bound. Every pair of admissibly perturbed projection subsequences converges in norm to a common point. The example refutes the global-regularity implication in Theorems A and 3.7 of the [published article](https://doi.org/10.1007/s10107-026-02374-w) in the unbounded intersecting case. [Dated comparison](../../PRIOR-WORK.md#stable-projections-without-global-regularity)

The [Lean package](lean/README.md) verifies the cone and halfspace counterexample, including stability for all admissible sequences and separation of at least $1/2$. The comparison to the published source, the stronger explicit $2/3$ separation in the paper, and the general fair-order theorem have written proof status.

Vincent Zhu directed the research. OpenAI Codex developed and checked the proofs with separate AI review.
