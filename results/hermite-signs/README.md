# Signs in multiple Hermite quadrature

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#signs-in-multiple-hermite-quadrature) · [Verification](#verification)

## Result

For every $n\ge1$, simultaneous quadrature for the three Gaussian weights uses $3n$ common nodes and is exact through degree $4n-1$. At and above the critical separation $c_*$, the first rule has $n$ positive weights followed by $2n$ strictly alternating weights starting positive. Here $c_*$ is the unique positive root of $2c^6-27c^4-108c^2-108$. This proves the first-rule conjecture in the footnote to [Van Assche and Vuerinckx, Theorem 5.4](https://epub.oeaw.ac.at/0xc1aa5572%200x003a341b.pdf#page=10) and includes equality at the threshold.

The paper also gives a sufficient first-gap criterion for the rule at the leftmost Gaussian center with arbitrary multiplicities. The criterion does not characterize necessity or the middle rule.

## Verification

The proof is written. The [Python checker](check.py) verifies the threshold identity and all 161 weight signs in 16 exact cases. A separate Codex session reviewed the written proofs, and four exact Lean statements passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed the argument, ran the checks and prepared the manuscript.
