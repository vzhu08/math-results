# Conditional convergence of the retained-mass exponent

[FoldedWire.mass_limit](AstraLive/Solution.lean) assumes a compact metric space, dense meshes, the stated cancellation identity and upper and lower exponential score estimates with vanishing errors. It gives a minimizer of the exponent and convergence of the normalized negative logarithm of the score to that value.

The [paper](../paper.pdf) gives the separate argument for the estimates, the inverse cost and the Gaussian transition.

[Check.lean](Check.lean) shows the exact declaration and prints its axioms. This pinned Lake project is licensed under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex formalized and checked the proof.
