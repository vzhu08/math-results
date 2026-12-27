# Stratified deviation comparisons for logarithmic integral formulas

[LogMoment.stratified_deviation](AstraLive/Solution.lean) compares the two smooth reference-to-prediction ratios for arbitrary samples with one point from each closed decade in the ranges indexed by 4 through 150 and 5 through 149. It verifies five strict comparisons for both formulas. The short denominator improves the original and Rev3.2 scores. The corrected denominator improves both those scores and the March 21 scores.

The declaration compares the ordered sums of squared pairwise differences, which are $2N(N-1)$ times the sample variance for sample size $N$. See the [paper](../paper.pdf) for the smooth reference formulas, the specific predictions and the relation to sample standard deviation.

[Check.lean](Check.lean) shows the exact declaration and prints its axioms. This pinned Lake project is licensed under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex formalized and checked the proof.
