# Verification of Unitary perfect numbers

[Main note](README.md) · [Entry module](Unitary.lean) · [Replay script](check-lean.sh)

The classification uses Hargrave’s reduction. Lean checks selected estimates. The exhaustive searches and their completeness arguments are separate.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Unitary.no_return`
- `Unitary.Tail.bound`
- `Unitary.reserve`
- `Unitary.Size.interval`
- `Unitary.Size.slack`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.
