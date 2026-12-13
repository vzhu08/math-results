# Verification of Four-cycles versus stars

[Main note](README.md) · [Entry module](Star.lean) · [Replay script](check-lean.sh)

Lean checks the construction and local lemma. The spectral argument and the infinite family are on paper.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Star.symmetric`
- `Star.loopless`
- `Star.unique_common`
- `Star.neighbors`
- `Star.order`
- `Star.no_star`
- `Star.local_bound`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.

For the separate finite checks run `python3 check.py`.
