# Conditional convergence of the cost

[FoldedWire.cost_limit](AstraLive/Solution.lean) assumes a compact metric space, continuous constraint and objective functions, a nonempty feasible set, and the stated necessary and sufficient cost estimates with vanishing constraint error. It gives a maximizer on the feasible set and convergence of the costs to its value.

The [paper](../paper.pdf) gives the separate argument for the required estimates in the compatible folded model.

[Check.lean](Check.lean) shows the exact declaration and prints its axioms. This pinned Lake project is licensed under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex formalized and checked the proof.
