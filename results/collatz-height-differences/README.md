# The possible differences of nearby Collatz heights

**Vincent Zhu** · Research direction · 20 December 2026 · Version 2

[Preprint](height-differences.pdf) · [LaTeX](height-differences.tex) · [Lean proof](HeightDensity.lean) · [Exact checks](check.py) · [Prior work](../../PRIOR-WORK.md#differences-of-nearby-collatz-heights)

## Distinct gaps at fixed spacing

Fix a positive spacing and consider pairs of starting values at that
distance whose trajectories both reach one. Collect the absolute
differences between their first arrival times, counting each value once.
Under the residue bound below, the set $A$ of these gaps satisfies

$$
d^*(A)\le 2\log_6(1.331964)<0.32.
$$

This upper Banach density bounds the fraction of possible gap values over arbitrarily long
intervals, uniformly in the position of the interval. It makes no assertion
about the proportion of starting values whose trajectories reach one.

For pairs with smaller start at least 973 times the spacing, the absolute height and
odd-count differences have simultaneous nonnegative integer coordinates in the
directions $(5,2)$ and $(8,3)$. In particular the height gap cannot be 16.
The paper treats the early adjacent pairs separately.

## Verification

[HeightDensity.lean](HeightDensity.lean) formalizes the density inequalities
in Theorem 3 of the paper. Its explicit hypothesis `OeisA153330.ResidueBound`
is the following estimate on every positive input reaching one.

$$
1 \le \frac{2^{H(n)}}{n\,6^{O(n)}} < 1.331964.
$$

Here $H(n)$ counts ordinary Collatz operations until the first visit to
one and $O(n)$ counts odd departures before that visit. The conclusion
of `OeisA153330.fixedSpacingDensity` is the exact upper Banach density
bound above for every positive spacing. The proof counts distinct gaps
in half-open intervals of integers, takes the supremum over all integer
translations, then takes the upper limit as the lengths tend to infinity.

The counting lemma `GapDensity.density_of_band` is independent of Collatz.
It uses rational approximations to an irrational rotation. On a block
of length $q$, `GapDensity.block_bound` bounds the number of hits
within distance $R$ of the integers by $2qR+3$. The approximation
error multiplies only the position inside the block. This makes the
estimate uniform over the choice of starting integer.

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From a Lake project with those dependencies, run the following command
with the path to the downloaded file.

```console
lake env lean HeightDensity.lean
```

The file prints six axiom reports. Each lists only `propext`,
`Classical.choice` and `Quot.sound`. The residue estimate appears in
the theorem type as a hypothesis, so it is absent from the axiom lists.
The first-arrival definitions are adapted from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d824babbad769d5dfaf05b19bed6958b6649987b/FormalConjectures/OEIS/153330.lean)
under [Apache 2.0](LICENSE-FC).

The paper also gives written arguments for the residue estimate,
the restrictions on nearby pairs and the local bound for heights.
These are outside the formal proof. The residue estimate uses [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033v1),
Lemma 2.20 and the external delay record of 2,456 in equation (34)
through 28,019,077,177,231,758,495. Replaying a record holder cannot
certify maximality over that range.

Run `python -B check.py` to reproduce the smaller census of 524,288 odd
cores, the threshold, the early adjacent pairs and the rational comparisons.
The calculation replaces the larger census used in (35).

## Earlier work

The deductions for Lu's second and third conjectures were already
recorded in the Left to Solve notes. For odd adjacent starts, [equations (94)–(99)](https://hexagonmath.org/pdf/2611.00033v1#page=70) already imply the joint coordinates by a change of variables. Our novelty assessment concerns the extension to every fixed positive spacing and the density bound for distinct gaps. See the [dated comparison](../../PRIOR-WORK.md#differences-of-nearby-collatz-heights)
for sources and limitations. Universal convergence remains open.

Version 2 adds the formal density proof and a rational-approximation argument
for the same bound as in [version 1](https://github.com/vzhu08/math-results/blob/4b56c98a850e7de88e6461e5d56b5b0defacc56b/results/collatz-height-differences/height-differences.pdf).

Vincent Zhu directed the research. OpenAI Codex agents developed and
reviewed the argument, wrote the code and prepared the paper.
