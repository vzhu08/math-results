# Verification of Independent sets in caterpillars and trees

[Main note](README.md) · [Entry module](AstraLive.lean) · [Replay script](check-lean.sh)

All six statements use actual independent vertex sets. The density conclusion is restricted to caterpillars.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Spine.sparsity`
- `Spine.density_zero`
- `Spine.restricted_abundance`
- `Spine.abundance`
- `Spine.tree_abundance`
- `Spine.tree_exponent`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.

For the separate finite checks run `python3 check.py`.
