# Multipliers in prime chains

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Spacing paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)
[Local admissibility paper (PDF)](localseed.pdf) · [LaTeX](localseed.tex) · [Source ZIP](localseed-source.zip)

For an increasing prime chain with $q_i\mid q_{i+1}-1$, [Erdős 695](https://numdam.org/item/AST_1979__61__73_0.pdf#page=10) asks whether $q_n^{1/n}$ tends to infinity. The limit remains unresolved here. These results give finite restrictions, growth bounds and local admissibility estimates.

## Interior of a bounded-multiplier chain

[Prior work](../../PRIOR-WORK.md#695-interior-multiplier-restriction)

A prime-chain segment entirely above 41 with every multiplier at most eight has only twos at positions at least 1054 steps from both ends, with the strict end convention of Proposition 3.

## Departure after 209 twos

[Prior work](../../PRIOR-WORK.md#695-exit-multiplier-restriction)

For a 216-term prime-chain segment above 211, when the first 209 multipliers equal two and the next differs, one of the six following multipliers including that departure is at least 12.

## Iterated-logarithm bound

[Prior work](../../PRIOR-WORK.md#695-iterated-logarithm-estimate)

In every infinite prime chain, multipliers at least ten recur infinitely often. For a finite segment starting above 41, the paper gives an iterated-logarithm lower bound with base 1024 for the truncated multiplier product.

## Conditional arbitrary-base bound

[Prior work](../../PRIOR-WORK.md#695-arbitrary-conditional-base)

If there are infinitely many primes for which two is a primitive root, the iterated-logarithm bound holds with every fixed integer base at least two.

## Conditional power gain

[Prior work](../../PRIOR-WORK.md#695-conditional-weighted-gain)

An eventual bound $	heta_2(x)\ge ax$ for the logarithmic weight of the primitive-root primes gives the power estimate for $\log(q_N+1)$ under $(2+\log(2)/a)^d<2$.

## Fixed admissible multipliers

[Prior work](../../PRIOR-WORK.md#695-fixed-multiplier-classification)

A fixed even multiplier $m>2$ is locally admissible at every length between two doubling runs exactly when it is a power of two and every odd primitive-root prime for two divides $m-2$.

## Least locally admissible multiplier

[Prior work](../../PRIOR-WORK.md#695-least-admissible-jump)

For two length-$r$ doubling runs, the logarithm of the least locally admissible multiplier exceeds $	heta_2(r+2)$ by at most $O(r^{2/3}\log^2(r+2))$.

## Many admissible jumps in one word

[Prior work](../../PRIOR-WORK.md#695-multiple-admissible-jumps)

For each fixed positive slack exponent, a single admissible word can include at least a constant times $\log r$ near-minimal jumps between length-$r$ doubling runs. The starting residue at a given prime works for the whole word.

## Rough integer chains with recurrent prime blocks

[Prior work](../../PRIOR-WORK.md#695-rough-chain-example)

An integer chain of at most exponential growth can have an arbitrarily prescribed least-factor bound and recurrent prime blocks of any fixed length. Its other terms may be composite.

## Verification

Two independent AI reviewers assessed the written arguments. The [finite checks](check.py), [exit enumeration](exits.py) and [local admissibility tests](local.py) reproduce the stated computations. Lean verification covers the [finite departure proposition](lean/README.md). Vincent Zhu directed the research. OpenAI Codex developed, tested and wrote the arguments and prepared the Lean proof.
