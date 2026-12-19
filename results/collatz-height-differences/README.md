# The possible differences of nearby Collatz heights

**Vincent Zhu** · Research direction · 19 December 2026

[Preprint](height-differences.pdf) · [LaTeX](height-differences.tex) · [Exact checks](check.py) · [Prior work](../../PRIOR-WORK.md#differences-of-nearby-collatz-heights)

## Distinct gaps at fixed spacing

Fix a positive spacing and consider pairs of starting values at that
distance whose trajectories both reach one. Collect the absolute
differences between their first arrival times, counting each value once.
Under the cited residue and delay inputs, the set $A$ of these gaps satisfies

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

The general proof is written. It uses [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033v1),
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

Vincent Zhu directed the research. OpenAI Codex agents developed and
reviewed the argument, wrote the code and prepared the paper.
