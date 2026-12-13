# Verification of A range obstruction for representation functions

[Main note](README.md) · [Entry module](Tafula.lean) · [Replay script](check-lean.sh)

The counterexample is formalized. The all-orders criterion has a written proof. The published Theorem 1.4 stands.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Tafula.obstruction`
- `Tafula.regularity`
- `Tafula.no_triples`
- `Tafula.counterexample`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.
