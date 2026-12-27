# The two largest exceptions in Erdős Problem 889

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip)

[Erdős and Selfridge](https://www.renyi.hu/~p_erdos/1967-21.pdf) conjectured both endpoints in 1967 (pp. 428–429). For a positive integer $n$, maximize the relevant count at $n+k$ over positive integer shifts $k$.

## Distinct prime divisors

[Prior work](../../PRIOR-WORK.md#889-maximum-330)

The largest $n$ for which every $n+k$ has at most one distinct prime divisor greater than $k$ is **330** (Theorem 1). The count is at least one at $k=1$.

## Exact prime-power components

[Prior work](../../PRIOR-WORK.md#889-maximum-80)

The largest $n$ for which every $n+k$ has at most one prime whose full prime-power component exceeds $k$ is **80** (Corollary 4). A full component is the prime raised to its exact exponent in $n+k$. Each lowercase witness is also a capital witness. The five lowercase exceptions above 80 fail the capital test at shifts 3, 6, 2, 2 and 2, respectively.

## Finite prime-support certificate

[Prior work](../../PRIOR-WORK.md#889-prime-support-certificate)

Suppose $0<n<2^{2^{21}}$, the least missing prime $p$ lies between 11 and 1,500,000, and $1\le k<p$ is the first positive shift with $p$ dividing $n+k$. If the prime factors of $n+k$ are exactly $p$ and the prime factors of $k$, then some shift through 5040 or at $2k$ yields two distinct prime divisors exceeding that shift (Proposition 2).

## Lean reduction for the bound at 330

[Prior work](../../PRIOR-WORK.md#889-conditional-reduction) · [Lean package](lean/README.md)

The checked declaration proves that 330 satisfies the distinct-prime condition unconditionally. Its exclusion of all larger values assumes the earlier height and divisibility bound, the primorial comparison and the finite prime-support certificate.

## Evidence and reproduction

The two endpoint proofs are computer-assisted written proofs. Run [check.py](check.py) to reproduce the finite certificate and primorial calculation, and [exceptions.py](exceptions.py) to reproduce both lists and the five exclusions. Both scripts use the Python standard library. Two separate AI reviewers independently checked the 30 certificate blocks, the small-prime cases and the endpoint deductions. Lean 4.36.0 checked the conditional reduction under the three standard axioms. The two complete endpoint proofs remain written. The growth questions in [Erdős Problem 889](https://www.erdosproblems.com/889) remain open here.

## Attribution and prior work

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the argument, and formalized the reduction. Erdős and Selfridge proposed both sharp endpoints and gave the finite lists. Earlier effective finiteness work includes [Chen](https://doi.org/10.5281/zenodo.22980220), [FGK666](https://github.com/FGK666/erdos-889-v1-finite), and [Kitamura](https://github.com/KitaKen1/erdos-889-capital-v1-finite), who also checked the capital list through 80. [Henriksson](https://doi.org/10.5281/zenodo.25298270) studied conditional growth.

The [Left to Solve R1 finiteness proof](https://lefttosolve.com/p/Erdos889.erdos_889.variants.v1_eq_1_finite) is credited to dk8827 with ivillar and MrSeizy. The present paper uses the separate [R2 H1–H3 results](https://github.com/lefttosolve2/open-math-agents/tree/525a32ce44275b618756f806cdfe88a5ce588191/proofs) as prior mathematics, with credit to GearoidDC, JordiPosthumus and eltociear and the contributors credited there. See Lemma 3 and the references in the paper for individual declarations and links.
