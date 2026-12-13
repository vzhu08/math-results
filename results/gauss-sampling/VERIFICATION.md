# Verification of Derivative sampling at Gauss nodes

[Main note](README.md) · [Entry module](Hager.lean) · [Replay script](check-lean.sh)

The Lean proof uses explicit quadrature assumptions. Higher derivatives and strict equality cases have written arguments.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Hager.interval_bound`
- `Hager.gauss_weights`
- `Hager.gauss_bound`
- `Hager.hager_gauss`
- `Hager.radau`
- `Hager.sharp`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.

For the separate finite checks run `python3 check_moments.py`.
