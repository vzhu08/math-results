# Lean verification of the integer frame minimum 16

[CatalystHeight.minimum_sixteen](AstraLive/Solution.lean) proves attainment and the universal lower bound for the exact integer-frame problem with coefficients 27 and 8. For three pairs of signed integer columns with determinants of absolute value one, and an arbitrary positive integer multiplier, the smallest maximum absolute entry of the difference tensor is 16.

This covers the arithmetic minimum at the first parameter in the [paper](../paper.pdf). The structural reduction from the general catalyst conversion, the remaining parameters and the asymptotic results are written. [Liu and Liu, Proposition 6.2](https://hexagonmath.org/pdf/2612.08714v1) supply the height-16 witness.

Use the pinned Lake environment. [Check.lean](Check.lean) shows the exact declaration and prints its axioms. The Lean package is licensed under [Apache-2.0](LICENSE).
