# Verification of Subtree polynomials and node reliability

[Main note](README.md) · [Entry module](Crossings.lean) · [Replay script](check-lean.sh)

The nine Lean statements cover the polynomial realizations, prescribed intersections and the 30-vertex counterexample. Further asymptotic claims have written arguments.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Crossings.realize`
- `Crossings.realize_reliability`
- `Crossings.prescribe`
- `Crossings.exactly`
- `Crossings.subtree_realization`
- `Crossings.tree_reliability`
- `Crossings.tree_prescribe`
- `Crossings.tree_exactly`
- `Crossings.reconstruction_counterexample`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.

For the separate finite checks run `python3 verify.py`.
