# One scale for a continuum of power moments

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#the-sharp-support-threshold-for-endpoint-balance)

## Sharp support threshold for endpoint balance

For $r>1$ and a balanced positive law with $E[Q+Q^r]=2$, the paper gives the largest support ratio that guarantees $E[Q]\le E[Q^p]\le E[Q^r]$ for every $1\le p\le r$. The ratio is 1 for $r\ge1+\sqrt2$. Below that cutoff it is the unique root above 1 of $(1+r)q\log q-q-q^r+2=0$. Any larger allowance has a two-point counterexample. [Lean verifies](endpoint/README.md) the sharp ratio and the balanced two-atom obstruction.

## Two small-spread regimes

[Prior work](../../PRIOR-WORK.md#two-regimes-for-small-spread-minimax-error)

For a fixed positive exponent interval, the first-order minimax error at small spread changes at the same ratio $1+\sqrt2$. The paper gives the coefficients and controls the remainder uniformly once the support is sufficiently small for that exponent interval. [Lean verifies](asymptotic/README.md) the uniform common-scale upper bound and matching two-exponent lower bound with the stated linear remainder.

## Two reciprocal moments

[Prior work](../../PRIOR-WORK.md#two-reciprocal-moments-with-one-denominator)

[Lean verifies](lean/README.md) the two signed error bounds and the common-scale minimax bounds for centered real probability laws supported in $[-\rho,\rho]$ with $0\le\rho\le1/16$.

## Stratified smooth integral scores

[Prior work](../../PRIOR-WORK.md#stratified-smooth-integral-score-comparisons)

For the smooth integral references in [PrimeGrid thread 11067](https://www.primegrid.com/forum_thread.php?id=11067), the paper compares two prediction formulas sharing a denominator. The short denominator $\log x+0.384$ lowers both sample deviations relative to the opening formulas and revision 3.2. The corrected denominator $h-0.052/h$, where $h=\log x+0.3863$, also improves both deviations relative to the literal March 21 pair. The comparisons quantify over every choice of one point per indexed closed decade in the two stated ranges. They concern the smooth references and sample standard deviation. [Lean verifies](deviation/README.md) the corresponding strict inequalities for the ordered sums of squared pairwise differences. Actual prime counts, root mean square error and award decisions are outside the claim.

## Verification

The original [rational certificate](certificate.py) and [benchmark](benchmark.py) reproduce the smooth-score checks. Independent AI reviewers assessed the analytic and numerical arguments. Vincent Zhu directed the research. OpenAI Codex developed and checked the arguments, formalized the endpoint, reciprocal-moment and stratified deviation bounds and prepared the manuscript.
